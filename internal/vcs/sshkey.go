// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import (
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"encoding/base64"
	"encoding/binary"
	"encoding/pem"
	"fmt"
	"strings"
)

// GenerateEd25519DeployKey generates a new OpenSSH-formatted `ssh-ed25519` keypair
// using only Go's standard library (`CGO_ENABLED=0`, zero external dependencies).
func GenerateEd25519DeployKey(comment string) (publicAuthorizedKey string, privatePEM []byte, err error) {
	cleanComment := strings.TrimSpace(comment)
	if cleanComment == "" {
		cleanComment = "proof-forest-deploy-key"
	}
	cleanComment = strings.Map(func(r rune) rune {
		if r <= 0x20 || r == 0x7f {
			return '-'
		}
		return r
	}, cleanComment)

	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return "", nil, fmt.Errorf("ed25519 key generation failed: %w", err)
	}

	const keyType = "ssh-ed25519"

	// 1. Public key wire blob: string("ssh-ed25519") || string(pub[32])
	var pubBlob bytes.Buffer
	writeSSHString(&pubBlob, []byte(keyType))
	writeSSHString(&pubBlob, pub)

	authorized := fmt.Sprintf("%s %s %s", keyType, base64.StdEncoding.EncodeToString(pubBlob.Bytes()), cleanComment)

	// 2. OpenSSH v1 unencrypted private section (padded to 8-byte block boundary)
	var checkBytes [4]byte
	if _, err := rand.Read(checkBytes[:]); err != nil {
		return "", nil, err
	}
	checkInt := binary.BigEndian.Uint32(checkBytes[:])

	var privSec bytes.Buffer
	_ = binary.Write(&privSec, binary.BigEndian, checkInt)
	_ = binary.Write(&privSec, binary.BigEndian, checkInt)
	writeSSHString(&privSec, []byte(keyType))
	writeSSHString(&privSec, pub)
	writeSSHString(&privSec, priv) // 64 bytes: 32-byte seed || 32-byte pubkey
	writeSSHString(&privSec, []byte(cleanComment))

	for pad := byte(1); privSec.Len()%8 != 0; pad++ {
		privSec.WriteByte(pad)
	}

	// 3. Outer `openssh-key-v1\x00` container
	var outer bytes.Buffer
	outer.WriteString("openssh-key-v1\x00")
	writeSSHString(&outer, []byte("none")) // ciphername
	writeSSHString(&outer, []byte("none")) // kdfname
	writeSSHString(&outer, nil)            // kdfoptions
	_ = binary.Write(&outer, binary.BigEndian, uint32(1))
	writeSSHString(&outer, pubBlob.Bytes())
	writeSSHString(&outer, privSec.Bytes())

	pemBytes := pem.EncodeToMemory(&pem.Block{
		Type:  "OPENSSH PRIVATE KEY",
		Bytes: outer.Bytes(),
	})
	return authorized, pemBytes, nil
}

func writeSSHString(buf *bytes.Buffer, data []byte) {
	_ = binary.Write(buf, binary.BigEndian, uint32(len(data)))
	if len(data) > 0 {
		buf.Write(data)
	}
}

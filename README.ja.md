# Proof Forest

[English](README.md) · **日本語**

[![CI](https://github.com/mobiusone-org/proof-forest/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/mobiusone-org/proof-forest/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/mobiusone-org/proof-forest?include_prereleases&label=release)](https://github.com/mobiusone-org/proof-forest/releases)
[![Lean 4](https://img.shields.io/badge/Lean_4-%E2%89%A5_4.36-2563eb)](https://lean-lang.org/)
[![Go Reference](https://pkg.go.dev/badge/github.com/mobiusone-org/proof-forest/proofforest.svg)](https://pkg.go.dev/github.com/mobiusone-org/proof-forest/proofforest)
[![License: AGPL-3.0-or-later](https://img.shields.io/badge/license-AGPL--3.0--or--later-blue)](LICENSING.md)

ブラウザ上の無限ホワイトボードで形式証明の導出木を可視化・対話的に構築し、**Lean 4**（`.lean`）の証明スクリプトと双方向に同期する証明支援環境です。

![Proof Forest — 導出木ホワイトボード・推論規則インスペクタ・Lean 4 ソースエディタ](docs/images/whiteboard-dark.png)

## 主な機能

- **導出木ホワイトボードによる証明の可視化・整理**
  - シークエント（$\Gamma \vdash \varphi$）・水平推論線・規則ラベルで構成された導出木を描画し、複数の定理ツリーを重ならないよう自動整列します。
  - ツリーの自由移動、前提部分木の切り離し配置、シークエントやキャンバスへのメモ付与、`Gentzen`（下から上）／`Top-Down` 表示の切り替え、長い仮定列 $\Gamma$ の省略、深い部分木の折りたたみ、定理間リンク表示、サイズ変更可能な `OVERVIEW` ミニマップに対応しています。
- **ホワイトボード上での対話的な証明構築**
  - 未証明ゴール（`sorry`）の右クリックメニューや `Inspector` ペインから、仮定 $\Gamma$・目標命題 $\varphi$・利用可能な定理（同一ファイルおよび `import` 先）に応じた推論規則候補が自動提示され、クリックで適用できます（任意の Lean 4 Tactic の直接入力も可能）。
  - ホワイトボード上での新規定理作成、サブゴールの独立補題としての切り出し、証明済み定理の `○` ポートから `sorry` へのドラッグ適用（必要に応じた宣言順の自動整列つき）を行えます。
- **Lean 4 コードとの双方向同期（`Board` / `Code` ビュー）**
  - ホワイトボード中心の `Board` ビューとエディタ中心の `Code` ビューを切り替えられ、シークエント選択と証明行ハイライト、および `.lean` 編集時のカーネル再検証（ホワイトボード配置は維持）が双方向に連動します。
  - シンタックスハイライト、インライン診断、文脈連動のコード補完、`\to` → `→` などの数式記号入力、スコープ認識・ファイル横断のシンボルリネーム、定理アウトライン移動、定義ジャンプ、定理ステータス・診断／出現箇所レール付きの1クリック移動コードミニマップを備えています。
- **マルチファイル管理・Git 連携・共有**
  - 複数ファイル構成のローカル `import` を自動解決しつつ、ホワイトボード上の座標やメモを `.proof-forest.json` サイドカーに分離保存することで `.lean` ファイルを純粋なまま保ちます（単一ファイル書き出し時は `/-! @proof-forest -/` コメント埋込も選択可能）。
  - `.lean`・フォルダ・`.zip` の入出力、`Files` ペインからの **Git** 管理（初期化・クローン・ブランチ操作・コミット・Pull / Push / Sync・SSH Deploy Key／トークン設定）、**公開 GitHub リポジトリの即時読み取り専用可視化**（`?gh=owner/repo[@ref]`・サブディレクトリ絞り込み `&dir=...`・導出の試行とワンクリック Fork）、共有環境での読み取り専用リンク公開や Fork に対応しています。
- **テーマ・文字サイズ調整と同梱サンプル**
  - **Dark Graphite** と紙面風の **Paper Light** テーマを即座に切り替えられ、UI・エディタ・導出木の数式サイズを `80%`〜`150%` で一括調整できます。
  - 5 種類の Lean 4 サンプルプロジェクト（直観主義論理 `IntuitionisticLogic.lean`、Hoare 論理 `HoareLogic.lean`、スタックコンパイラ検証 `StackCompiler.lean`、3 ファイル構成の型安全性証明 `TypeSafety/`、1,650 ノード超の大規模ベンチマーク `ScaleVerification.lean`）を同梱しています。

| Paper Light テーマ・マルチファイル ＆ Git | コード中心の `Code` ビュー |
| :---: | :---: |
| ![Paper Light テーマでのマルチファイル構成と Git パネル](docs/images/multifile-light.png) | ![中央エディタ・コードミニマップと導出木プレビューを並べた Code ビュー](docs/images/code-view.png) |

## はじめかた

### Docker Compose で起動する（推奨）

Web サーバと隔離された Lean 4 ワーカーコンテナを起動します。ワークスペースは `./workspaces/` に保存されます。

```bash
docker compose up -d --build
```

- ブラウザで `http://127.0.0.1:8080` を開きます。
- 停止するときは `docker compose down` を実行します。

### 単一バイナリで直接起動する

ローカル環境に Lean 4（`PATH` または `~/.elan/bin`）が必要です。

```bash
go build -o proof-forest .
./proof-forest -addr 127.0.0.1:8420
```

ブラウザで `http://127.0.0.1:8420` を開いてください。

Web サーバを起動せずに CI 品質ゲート・演習課題の自動採点・事前検証済み導出木バンドルの生成を行う場合は `proof-forest verify` サブコマンドを利用できます（Lean 4.36+ 対応、非対応の `lean-toolchain` は終了コード `3` / `unsupported_toolchain` でスキップ）：

```bash
./proof-forest verify -fail-on-sorry -fail-on-custom-axioms ./path/to/lean-project
./proof-forest verify -out ./verified-bundle -json ./path/to/lean-project
```

## 主な操作・ショートカット

| 操作 | 動作 |
| :--- | :--- |
| **`Select & Move`（`V`）・空白ドラッグ / `Shift + クリック`** | 複数の導出木やメモを範囲選択／追加選択して一括移動（`Esc` で解除） |
| **右ドラッグ / `Pan`（`H`） / `Space` + ドラッグ / 2本指スクロール** | 任意の位置からホワイトボードをパン移動 |
| **ピンチ / ホイール** | カーソル位置基準のズーム（左上 `100%` でリセット、`F` で全体表示） |
| **定理キャプション / 結論シークエントのドラッグ** | 導出木全体の移動（シークエントに紐づけたメモも追従） |
| **キャプション右端 `○` ポートのドラッグ** | 証明済み定理を別の木の `sorry` ゴールへ適用 |
| **前提シークエントのドラッグ** | 部分木の切り離し配置（`◦ ⊢ φ` スタブのダブルクリックで復帰） |
| **シークエントの右クリック** | 推論規則の適用・独立補題への切り出し・前提の折りたたみ・`sorry` へのリセット |
| **空白キャンバスの右クリック ・ `T` / `N`** | 新規定理の作成（`T`）・メモ追加（`N`、`⇧N` で選択中シークエントに付与） |
| **`Board` / `Code`（`⌘\`）・Fullscreen（`\`）** | ホワイトボード主軸／コード主軸の切り替え ・ ホワイトボード最大化（`E` / `B` で左右ペイン開閉） |
| **`\to` + `Space` / `Tab`** | `Source`・`Inspector`・ダイアログでの数式記号入力（`?` で一覧・クイックツアー表示、JIS `¥` キー対応） |
| **`Source` 内の右クリック** | シンボル移動／リネーム・ホワイトボード連動・補題切り出し／メモ・クリップボードメニュー（`⇧ + 右クリック` でブラウザ標準メニュー） |
| **`Source` 内 `Ctrl + Space` ・ `F2` ・ `F12` / `⌘ + クリック`（`⇧F12`）** | 文脈連動コード補完 ・ 仮定／ファイル横断リネーム ・ 定義行／`import` 先へジャンプ（`⇧F12` で参照箇所一覧） |
| **`Source` 内 `⌘P`（`⌘⇧P` / `⌘⇧F`）・ `⌘F`** | ファイル切替／`:行番号` ジャンプ・ワークスペース全体のシンボル／全文検索 ・ ファイル内検索＆置換 |
| **`Source` 内 `⌘/` ・ `Alt + ↑/↓` ・ `⌘↵` ・ `⌘S`** | コメント切り替え ・ 前後の未完ゴール／診断へ移動 ・ 再検証（Elaborate） ・ 保存＆再検証 |
| **`⌘Z` / `⌘⇧Z`** | 証明ステップ・レイアウト操作の Undo / Redo |

## 運用設定・アーキテクチャ

### アーキテクチャ概要

- **外部依存ゼロの単一バイナリ＆埋め込み公開パッケージ**: Go 標準ライブラリ（`CGO_ENABLED=0`）のサーバとバニラ ES モジュールのフロントエンドのみで動作し、`github.com/mobiusone-org/proof-forest/proofforest` パッケージからカスタム `Store`（および任意の `ForestCacheStore` / `GitWorkspaceStore`）・読み取り専用 `VerificationStore`・VCS `Vault`・`Authenticator` を注入して外部 Go モジュールへ埋め込むことも可能です。
- **サンドボックス化された Lean 4 検証**: 既定では外部通信遮断・読み取り専用ルート FS の `lean-worker` コンテナ上で **`proof-only` モード**として動作し、`#eval`・任意 IO・メタ拡張を遮断しつつユーザ定義 `axiom` への依存を検出します。ローカル単一ユーザ環境でフルメタプログラミング機能や Mathlib を使う場合は `LEAN_WORKER_TARGET=worker-full PROOF_FOREST_LEAN_MODE=full docker compose up -d --build` または `LEAN_WORKER_TARGET=worker-mathlib PROOF_FOREST_LEAN_MODE=full docker compose up -d --build`（単一バイナリ時は `-lean-mode full`）を指定してください。Mathlib 利用時は `import Mathlib.Tactic` 等の個別指定や 1 行目に `module` を置く `module` + `import Mathlib` が省メモリ・高速で推奨されます。非 `meta` 定義の `#eval` 等を含む従来互換の `import Mathlib` も利用でき、メモリに余裕がある環境では `LEAN_WORKER_MEM_LIMIT=8g`（`compose.multi.yaml` 利用時は `LEAN_MATHLIB_MEM_LIMIT=8g`）の指定でキャッシュ常駐性を高められます。
- **高速描画**: 2D R-Tree 空間インデックス・マルチ解像度 Canvas2D ミップタイルキャッシュ・仮想化されたソース／コードミニマップ描画により、1,000 ノード超の導出木群や数千行規模のファイルでも 60〜120 FPS を維持します（左下 `METRICS` で確認可能）。

### 共有環境・リバースプロキシ配下での公開（`AUTH_MODE=public` / `proxy`）

非ループバック環境で TLS 終端プロキシの背後に公開する場合は、`PROOF_FOREST_ALLOWED_HOSTS`（例：`"proof.example.edu"`）とあわせて、`AUTH_MODE=public`（サーバ側ディスク書き込みゼロ・ブラウザ側自動ドラフト保護つきの公開プレイグラウンド）または `AUTH_MODE=proxy` + `TRUSTED_PROXY_CIDRS`（認証プロキシと連携したユーザ別ワークスペース保存・3 段階公開範囲 `private` / `members`（ログインユーザ向けポータル検索・ピン留め） / `public`（計算資源ゼロ消費の未ログイン静的リンク閲覧＋ポータル掲載）・ワンクリック Fork。任意の `PROOF_FOREST_AUTH_LOGIN_URL` / `PROOF_FOREST_AUTH_LOGOUT_URL` および `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true` による未ログイン試用からの SSO 引き継ぎも併用可）を設定してください。

`AUTH_MODE=proxy` を使用する際は、ヘッダ偽装によるなりすましを防ぐため以下の **2 条件** を必ず満たしてください。

1. **ポート `8420` へはリバースプロキシ経由でのみ到達可能にすること。** 同一ホスト上のプロキシからは `PROOF_FOREST_BIND_ADDR=127.0.0.1` を維持し、コンテナ間接続では `8420` を外部公開せず内部ネットワークで接続してください（`0.0.0.0:8420` を公開したまま Docker ブリッジサブネットを `TRUSTED_PROXY_CIDRS` に含めないでください）。
2. **プロキシ側で外部からの認証・転送ヘッダを破棄・上書きすること。** クライアントが送信した `X-Forwarded-User`（または `PROOF_FOREST_PROXY_USER_HEADER`・`PROOF_FOREST_PROXY_DISPLAY_HEADER`）・`X-Forwarded-For`・`X-Forwarded-Proto` を未認証リクエストを含め必ず除去／上書きしてください。

手元で `AUTH_MODE=proxy`（`Caddy` 内部 TLS + `Authelia` SSO、検証用アカウント `prof` / `alice` / `bob`・パスワード共通 `proof-forest-lab` ※実運用時はシークレット等を差し替え）を試す場合は、[`deploy/proxy-auth/`](deploy/proxy-auth/compose.yaml) の最小サンプルを起動して `https://127.0.0.1:8443` を開いてください（認証なしの `http://127.0.0.1:8080` と同時に常時起動でき、`make verify-up` / `make verify-up-multi` / `make verify-status` / `make verify-down` で両環境を一括操作できます。`verify-up-multi` は [`compose.multi.yaml`](compose.multi.yaml) を重ねて複数バージョン・`proof-only` / `full`・`Mathlib` ワーカーを同時公開します）。

```bash
docker compose -f deploy/proxy-auth/compose.yaml up -d --build
```

<details>
<summary>環境変数リファレンス</summary>

| 環境変数 | 既定値 | 用途 |
| :--- | :--- | :--- |
| `AUTH_MODE` | `none` | `none`（ローカル単一ユーザ）、`public`（保存なし公開プレイグラウンド）、`proxy`（認証プロキシ連携＋`private`/`members`/`public` 共有＋ポータル検索・ピン留め＋Fork） |
| `PROOF_FOREST_BIND_ADDR` / `PROOF_FOREST_PORT` | `127.0.0.1` / `8080` | `compose.yaml` でのホスト側バインド IP と公開 HTTP ポート。`AUTH_MODE=none` や `full` モードの誤公開を起動時に防止 |
| `PROOF_FOREST_ALLOWED_HOSTS` | ループバックのみ | 許可する `Host` ヘッダまたは `.domain` サフィックスのカンマ区切り（例：`proof.example.edu`） |
| `TRUSTED_PROXY_CIDRS` | `127.0.0.0/8,::1/128` | `X-Forwarded-*` ヘッダを信頼するプロキシ送信元 IP / CIDR リスト |
| `PROOF_FOREST_PROXY_USER_HEADER` | `X-Forwarded-User` | `proxy` モードで認証済みユーザ ID を受け取るヘッダ名 |
| `PROOF_FOREST_PROXY_DISPLAY_HEADER` | *(空)* | `proxy` モードでポータル共有時の公開表示名（`ownerLabel`）を受け取る任意のヘッダ名（例：`X-Forwarded-Preferred-Username`） |
| `PROOF_FOREST_AUTH_LOGIN_URL` / `PROOF_FOREST_AUTH_LOGOUT_URL` | *(空)* | `proxy` モードでのサインイン／サインアウト遷移先 URL（`/path` または `https://...`、例：`/oauth2/sign_in`） |
| `PROOF_FOREST_UI_EXTENSION_URL` | *(空)* | `/api/status` で公開する任意の同一オリジン UI 拡張 ES モジュール相対パス（例：`/ext/integration.js`、`script-src 'self'` を維持） |
| `PROOF_FOREST_SOURCE_URL` | `https://github.com/mobiusone-org/proof-forest` | `/api/status` および UI の `Source` リンクに表示する公開ソースリポジトリ URL（AGPL-3.0 第 13 条に基づき改変版をネットワーク公開する運用者は、自身の公開リポジトリ URL を設定してください） |
| `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND` | `false` | `proxy` モードで未ログイン訪問者にも組み込みサンプルと内部ユーザの `public` リンク上での一時検証（導出試行）を許可（`false` でも `public` リンクのワーカー起動ゼロ静的閲覧は可能。外部 GitHub 取得は含まない） |
| `PROOF_FOREST_ALLOW_PUBLIC_GITHUB` | `false`（`proxy` 時） / `true`（`public` 時） | 未ログイン訪問者による任意の公開 GitHub リポジトリ読み取り専用閲覧（`?gh=owner/repo`）の許可。`proxy` モードでは `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true` とは独立に既定で無効（ログイン済みの内部ユーザのみ利用可） |
| `PROOF_FOREST_ALLOW_PUBLIC_LISTING` / `PROOF_FOREST_MAX_PUBLIC_LISTED` | `true` / `100` | 共有モードでのサーバ内ポータル共有（`members` / `public`）の許可（講義・試験等で `false` にすると `private` のみに制限）とポータル掲載上限 |
| `PROOF_FOREST_ALLOW_INSECURE_NONE` / `PROOF_FOREST_ALLOW_INSECURE_HTTP` | `false` | 非ループバックでの `AUTH_MODE=none` 許可 ／ 非ループバック `proxy` での平文 HTTP 許可 |
| `PROOF_FOREST_WORKSPACES_DIR` | `./workspaces` | ワークスペース永続化ディレクトリ（既定では通常ワークスペースあたり最大 `250` ファイル／`32 MiB`） |
| `PROOF_FOREST_MAX_WORKSPACE_FILES` / `PROOF_FOREST_MAX_WORKSPACE_MB` | `250` / `32` | ワークスペースあたりの最大証明ファイル数・最大サイズ（MiB）。セルフホスト環境では `0` または `unlimited` で上限撤廃可 |
| `PROOF_FOREST_CACHE_FLUSH_INTERVAL` | `15s` | 全永続ワークスペース対象の遅延書き出し `.forest-cache` 定期フラッシュ間隔（`0s` で即時同期書き出し。`SIGINT` / `SIGTERM` 終了時にも未書き出し分をフラッシュ） |
| `PROOF_FOREST_MAX_WORKSPACES_PER_USER` / `PROOF_FOREST_LEGACY_OWNER` | `64` / *(空)* | 共有モードでのユーザ別最大ワークスペース数 ／ 既存の所有者未設定ワークスペースを引き継ぐユーザ ID |
| `PROOF_FOREST_LEAN_MODE` | `proof-only` | `proof-only`（`#eval`・IO・メタ拡張遮断）または `full`（ローカル単一ユーザ専用） |
| `PROOF_FOREST_WORKERS` / `PROOF_FOREST_DEFAULT_ENV` | *(`LEAN_WORKER_URL` またはローカル)* / *(先頭環境)* | Worker API v1 エンドポイントのカンマ区切りリスト（`environment.id` ごとに環境カタログ／レプリカプールを自動構成）と既定環境 ID |
| `PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS` | `false` | セルフホスト `AUTH_MODE=proxy` またはループバック `none` 時に、隔離された任意評価ワーカー（Mathlib・Rocq 等）の利用を許可 |
| `PROOF_FOREST_ENV_ID` / `PROOF_FOREST_ENV_LABEL` | `lean4-<mode>` / *(自動)* | ワーカーコンテナが `/v1/info` で申告する環境 ID と基盤ツールチェイン表示名（例：`Lean 4.37.1`、ポリシー／構成接尾辞は含めない） |
| `LEAN_WORKER_URL` / `LEAN_WORKER_PROCS` / `LEAN_WORKER_TIMEOUT` | *(ローカル)* / `2`（`compose`） / `10s`（`full` 時 `25s`） | `lean-worker` URL（複数カンマ区切り可）、常駐プロセス数（`1..16`）、1 検証あたりタイムアウト |
| `LEAN_SUBPROCESS_MAX_RSS_MB` / `LEAN_SUBPROCESS_RECYCLE_RSS_MB` / `LEAN_SUBPROCESS_MAX_REQS` | `1536`（`worker-mathlib` は `2560`） / `1024`（`1792`） / `250` | サブプロセス強制終了 RSS 上限、リクエスト後再起動 RSS 閾値、リクエスト回数上限 |
| `LEAN_ISOLATE_ACTORS` | `true`（`full` 時） / `false`（`proof-only` 時） | `full`（`unrestricted`）ワーカーで `ActorKey` が変化（または未指定）した際にサブプロセスとスロット専用 `TMPDIR` を再起動・消去し、同一アクターの連続要求ではウォーム `EnvCache` を維持（プロセス・一時領域レベルの衛生隔離。非信頼マルチテナントではコンテナ単位分離や `LEAN_WORKER_PROCS=1` との併用を推奨） |
| `PROOF_FOREST_MAX_CONCURRENT_ELAB` / `PROOF_FOREST_MAX_QUEUE_DEPTH` | ワーカー総容量 / `32` | 全体同時検証数と待機キュー上限 |
| `PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT` / `PROOF_FOREST_MAX_PER_ACTOR_QUEUED` | `1`（4スロット以上は `2`） / `6` | ユーザ／IP ごとの同時実行数・待機数上限 |
| `PROOF_FOREST_TIMEOUT_STRIKES` / `PROOF_FOREST_TIMEOUT_WINDOW` / `PROOF_FOREST_TIMEOUT_COOLDOWN` | `2` / `60s` / `15s` | 連続タイムアウト検知回数、集計ウィンドウ、クールダウン期間 |
| `PROOF_FOREST_SECRETS_DIR` / `PROOF_FOREST_SECRET_KEY` | `<workspaces>/.vcs-vault` / *(自動生成)* | Git 認証情報・Deploy Key の暗号化保管ディレクトリとマスター鍵（`AES-256-GCM`） |
| `PROOF_FOREST_GIT_RESTRICT_HOSTS` | *(制限なし)* | サーバからの外向き Git 接続を許可するホストまたは `.domain` サフィックスのホワイトリスト（例：`github.com,gitlab.example.edu`） |
| `PROOF_FOREST_GIT_ALLOWED_HOSTS` / `PROOF_FOREST_GIT_SHARED_CONFIG` | *(公開ホスト)* / *(空)* | SSRF ガードで例外許可するプライベート／オンプレミス Git ホスト ／ サーバ共有 Git 認証情報 JSON パス |
| `PROOF_FOREST_GIT_AMBIENT` / `PROOF_FOREST_MAX_GIT_WORKSPACE_MB` | `true`（ホスト `none` 時、`compose` は `false`） / `128` | ホスト OS 側 Git 認証情報の利用許可（`AUTH_MODE=none` 専用） ／ Git ワークスペース最大サイズ（MiB、`0` または `unlimited` で上限撤廃可） |
| `PROOF_FOREST_GITHUB_TOKEN` | *(空)* | 公開 GitHub リポジトリ読み取り専用ビューア（`?gh=owner/repo`）のアーカイブ取得レート制限緩和用の任意トークン |

</details>

## コントリビューション

コントリビューションを歓迎します。開発環境の準備、テスト実行方法、SPDX ライセンスヘッダー規則、Pull Request の手順については [`CONTRIBUTING.md`](CONTRIBUTING.md) を、行動規範については [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) をご確認ください。外部からのコントリビューションの受け入れには個人向け CLA（[`CLA.md`](CLA.md)）への電子署名が必要です。

セキュリティ上の脆弱性を発見された場合は、公開 Issue ではなく [`SECURITY.md`](SECURITY.md) の手順に従って非公開でご報告ください。

## ライセンス

Proof Forest は **GNU Affero General Public License v3.0 or later**（`AGPL-3.0-or-later`）のもとで提供されています（全文は [`LICENSE`](LICENSE) を参照）。[`examples/`](examples/) 配下の組み込み Lean 4 サンプルファイルは **Apache-2.0**（[`examples/LICENSE`](examples/LICENSE)）で提供されており、ご自身のプロジェクトへ自由に取り込めます。

適用範囲、利用者が作成した証明成果物の扱い、Worker API v1・Go パッケージ埋め込み・UI 拡張の境界、およびライセンスに関する問い合わせ窓口（`licensing@mobiusone.org`）については [`LICENSING.md`](LICENSING.md) を参照してください。

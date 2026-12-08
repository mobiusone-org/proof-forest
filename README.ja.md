# Proof Forest

[English](README.md) · **日本語**

ブラウザ上の無限ホワイトボードで **`bussproofs.sty` 形式の導出木（Derivation Tree）** を自由に配置・対話構築し、証明スクリプト（Lean 4 `.lean`）との完全なラウンドトリップ互換を維持する証明支援インターフェースです。

## 特長

- **`bussproofs.sty` スタイルの数式導出木 × 非重複自動整列**
  - カード枠や不要な垂直エッジを排し、シークエント（$\Gamma, h : P \vdash Q$）と水平推論線・右横の規則名ラベル（`→I`, `∧I`, `App`, `Ind` 等）のみで構成される論文品質の導出木を描画します。
  - オフスクリーン計測に基づき、部分木・右横の規則ラベル・複数の定理ツリー全体のバウンディングボックスを厳密に計算し、重ならないよう自動整列します。
  - 上部ヘッダーのテキストサイズ設定（`85%`〜`150%`）に応じて、UI パネル・コードエディタ・導出木のシークエント寸法および推論線幅が連動して再計測されます。
- **永続マルチファイル Workspace × ローカル `import` 解決**
  - 単一ファイル構成から複数ファイル構成まで、すべてサーバ上の永続プロジェクトディレクトリ（`./workspaces/<project-id>/`）として一元管理します（純粋な `.lean` ファイルと `<Stem>.proof-forest.json` レイアウトサイドカーを分離保存）。
  - `.lean` / `.zip` ファイルやローカルフォルダ丸ごとのドラッグ＆ドロップ Import、および Workspace `.zip` / 単体ファイルの Export（サイドカー方式・コメント埋込方式）に対応しています。
  - 同一 Workspace 内の `import TypeSafety.Syntax` 等をトポロジカル順で自動解決し、インポート先の公開定理を `Lem (...)` 規則候補として提案・接続できます（循環 `import` の自動検出診断つき）。
- **マルチカーネル対応 `Source Studio` × 双方向同期**
  - 将来の他カーネル（Rocq `.v` 等）追加を見据え、バックエンドの [`driver.go`](internal/lean/driver.go)（`ProverDriver`）とフロントエンドの [`web/js/languages/`](web/js/languages/)（`LanguageProfile`）で証明器固有の構文・語彙・コメント体系を分離しています。
  - ゼロ依存のシンタックスハイライト（CSS Custom Highlight API ＋ フォールバック）、同一シンボルの自動強調、シークエント文脈（$\Gamma$・$\phi$）連動コード補完、スコープ認識・Workspace 横断リネーム（導出木配置の自動引き継ぎ＋カーネル再検証つき）、フォーカス中定理の範囲ブラケット＆背景帯表示、インライン診断波線、Theorem Outline ジャンプ、ローカル `import` 先ファイルへのワンクリック遷移、および `\to` → `→` 等のバックスラッシュ数式補完を備えています。
- **ホワイトボード上での対話型証明構築**
  - 未証明ゴール（`sorry`）に対して、仮定列 $\Gamma$・ゴール $\phi$・同一ファイルおよびインポート済み定理群から推論規則候補を自動生成し、ワンクリックで適用できます。
  - 自由な Tactic 入力、空白キャンバスやシークエントの右クリックメニュー、サブゴールの独立補題切り出し（`Extract Theorem…`）、定理 `○` ポートから `sorry` へのドラッグ接続（定義順の自動整列つき）、前提部分木の切り離し配置（参照スタブ `◦ ⊢ φ` 表示）、ファイル別の Undo / Redo（`⌘Z` / `⌘⇧Z`）に対応しています。
- **5種の形式検証デモスイートを標準同梱**
  - 直観主義論理と Gödel–Gentzen 二重否定翻訳（`IntuitionisticLogic.lean`）、Hoare 論理とループ不変条件（`HoareLogic.lean`）、スタックマシンコンパイラ正当性証明（`StackCompiler.lean`）、3モジュール構成の CBV 型安全性証明（`TypeSafety/{Syntax,Progress,Preservation}.lean`）、および約 1,650 ノードの大規模検証＆描画ベンチマーク（`ScaleVerification.lean`）を収録しています。
- **ダークグラファイト / ペーパーライト普遍フラットカラースキーム**
  - ルートセマンティックトークンのみで構成されたマットなダークテーマと論文紙面風のライトテーマ（`Paper Light`）をワンクリックで切り替えられます。
- **分離カーネルコンテナ構成 × 単一バイナリの可搬性 × 高速描画**
  - `CGO_ENABLED=0` の Go 標準ライブラリとバニラ ES モジュールのみで構築されており、外部ランタイム依存はありません。
  - 外部ネットワーク遮断・Read-Only ルートFSで隔離されたウォーム `lean-worker` コンテナ（インメモリ環境キャッシュ搭載）を通じて `InfoTree` / `MetavarContext` からシークエント遷移と診断を高速抽出します。
  - 2D R-Tree 空間インデックス（$O(\log N)$ カリング）、3段階 LOD、オンデマンドレンダリングにより、`ScaleVerification.lean`（約 1,650 ノード）でも 60〜120 FPS で動作します（左下 `METRICS` から実効 FPS や描画時間を確認可能）。

## 起動方法

### A. 分離コンテナ構成で起動する場合（推奨：Docker / Colima）
軽量な Web/API コンテナ（`proof-forest`）と、サンドボックス隔離された軽量 Lean 4 カーネルコンテナ（`lean-worker`：既定は `worker-slim` 証明専用イメージ）の 2 コンテナ構成で起動します。Workspace データは `./workspaces/` に永続化されます。

```bash
docker compose up -d --build
```
* ブラウザで `http://127.0.0.1:8420` を開くと利用できます。
* 既定では任意コード実行・メタ拡張を遮断した **`proof-only`（証明専用）モード**で動作します（利用者定義 `axiom` への依存も自動検出し区別表示します）。手元のループバック単独利用でフル Lean 機能を使う場合は `LEAN_WORKER_TARGET=worker-full PROOF_FOREST_LEAN_MODE=full docker compose up -d --build`（単一バイナリ起動時は `-lean-mode full`）を指定してください。
* 非ループバック環境で公開・共有する場合は、TLS 終端プロキシの後ろで `PROOF_FOREST_ALLOWED_HOSTS="proof.example.edu"` とあわせて、`AUTH_MODE=public`（サーバ側ディスク書き込みゼロの Lean 4 Web 型公開プレイグラウンド）または `AUTH_MODE=proxy` + `TRUSTED_PROXY_CIDRS`（`oauth2-proxy`・Authelia・Caddy・Cloudflare Access・Tailscale 等の認証ヘッダに基づく個人 Workspace 保存・`unlisted` リンク共有・ワンクリック Fork。`PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true` で未ログイン試用も併用可）を設定してください。
* 停止する場合は `docker compose down` を実行してください。

### B. ホスト単一バイナリで直接起動する場合
```bash
go build -o proof-forest .
./proof-forest -addr 127.0.0.1:8420
```
ブラウザで `http://127.0.0.1:8420` を開いてください（ホスト上の `lean` ツールチェインを検出してローカルワーカーを起動します。導出木の生成・対話編集には Lean 4 環境が必要です）。

### C. 共有環境・リバースプロキシ配下での運用（`AUTH_MODE=public` / `proxy`）

`AUTH_MODE=proxy`（`TRUSTED_PROXY_CIDRS` 内のピアからの `X-Forwarded-User` ヘッダを信頼するモード）を利用する際は、以下の **2 つの前提条件** を必ず満たしてください。いずれかが崩れると、第三者が任意のユーザになりすまして非公開 Workspace の閲覧・書き換え・削除を行えます。

1. **アプリケーションポート（`8420`）へはリバースプロキシ経由でのみ到達可能にすること。** 同一ホスト上のプロキシから接続する場合は `PROOF_FOREST_BIND_ADDR=127.0.0.1` を維持し、コンテナ間接続とする場合は `8420` を外部公開せず専用内部ネットワークで接続してください。`0.0.0.0:8420` を公開したまま Docker ブリッジのサブネットを `TRUSTED_PROXY_CIDRS` に追加すると、NAT により外部クライアントの送信元 IP がブリッジゲートウェイに見え、全クライアントが信頼済みプロキシ扱いになるため絶対に行わないでください。
2. **プロキシ側で外部から届いた認証・転送ヘッダを必ず破棄・上書きすること。** クライアントが付与した `X-Forwarded-User`（または `PROOF_FOREST_PROXY_USER_HEADER` 指定ヘッダ）・`X-Forwarded-For`・`X-Forwarded-Proto` をプロキシで無条件に除去／上書きしてください（`PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true` 時の未認証リクエストを含む）。

| 環境変数 | 既定値 | 用途 |
| :--- | :--- | :--- |
| `AUTH_MODE` | `none` | `none`（ローカル単一ユーザ）、`public`（ディスク書き込みゼロの公開プレイグラウンド）、`proxy`（認証プロキシ連携＋`unlisted` 共有＋Fork） |
| `PROOF_FOREST_BIND_ADDR` | `127.0.0.1` | コンテナ公開時のホスト側バインド IP（`compose.yaml` 用、設定時は公開検査で `-addr` より優先）。`AUTH_MODE=none` や `full` の誤公開を起動時に防止 |
| `PROOF_FOREST_ALLOWED_HOSTS` | ループバックのみ | 許可する `Host` ヘッダまたは `.domain` サフィックスのカンマ区切り（例：`proof.example.edu`） |
| `TRUSTED_PROXY_CIDRS` | `127.0.0.0/8,::1/128` | `X-Forwarded-*` ヘッダを信頼するプロキシ送信元 IP / CIDR リスト |
| `PROOF_FOREST_PROXY_USER_HEADER` | `X-Forwarded-User` | `proxy` モードで認証済みユーザ ID を受け取るヘッダ名 |
| `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND` | `false` | `proxy` モードで未ログイン訪問者にもプレイグラウンド試用・`unlisted` 閲覧を許可 |
| `PROOF_FOREST_ALLOW_INSECURE_NONE` / `PROOF_FOREST_ALLOW_INSECURE_HTTP` | `false` | 非ループバックでの `AUTH_MODE=none` 許可／非ループバック `proxy` での平文 HTTP 許可（明示指定用） |
| `PROOF_FOREST_WORKSPACES_DIR` | `./workspaces` | Workspace 永続化ディレクトリ（`none` を含む全モードで 1 Workspace あたり最大 `250` ファイル／`32 MiB`） |
| `PROOF_FOREST_MAX_WORKSPACES_PER_USER` / `PROOF_FOREST_LEGACY_OWNER` | `64` / *(空)* | 共有モードでのユーザ別最大 Workspace 数 ／ 既存の所有者未設定 Workspace を起動時に引き継ぐユーザ ID |
| `PROOF_FOREST_LEAN_MODE` | `proof-only` | `proof-only`（`#eval`・IO・メタ拡張遮断）または `full`（ローカル単一ユーザ専用） |
| `LEAN_WORKER_URL` / `LEAN_WORKER_PROCS` / `LEAN_WORKER_TIMEOUT` | *(ローカル)* / `2`（`compose`） / `10s`（`full` 時 `25s`） | `lean-worker` URL（カンマ区切り複数指定可）、ワーカーあたり常駐プロセス数（`1..16`）、1 検証あたりタイムアウト |
| `LEAN_SUBPROCESS_MAX_RSS_MB` / `LEAN_SUBPROCESS_RECYCLE_RSS_MB` / `LEAN_SUBPROCESS_MAX_REQS` | `1536` / `1024` / `250` | サブプロセス強制終了 RSS 上限、リクエスト後の再起動 RSS 閾値、リクエスト回数上限 |
| `PROOF_FOREST_MAX_CONCURRENT_ELAB` / `PROOF_FOREST_MAX_QUEUE_DEPTH` | ワーカー総容量 / `32` | 全体同時検証数と Fair Queue 待機上限（満杯時は `503` または `elaborationSkipped`） |
| `PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT` / `PROOF_FOREST_MAX_PER_ACTOR_QUEUED` | `1`（4スロット以上は `2`） / `6` | アクター（ユーザ／IP）ごとの同時実行数・待機数上限（超過時は `429`） |
| `PROOF_FOREST_TIMEOUT_STRIKES` / `PROOF_FOREST_TIMEOUT_WINDOW` / `PROOF_FOREST_TIMEOUT_COOLDOWN` | `2` / `60s` / `15s` | 連続タイムアウト検知回数、集計ウィンドウ、クールダウン期間 |

## 主な操作

| 操作 | 動作 |
| :--- | :--- |
| **`Select & Move`（`V`）：空白ドラッグ / `Shift` + クリック** | 複数の導出木・独立メモを矩形範囲選択／追加選択し、ドラッグで一括移動（`Esc` で解除） |
| **右ドラッグ / `Pan`（`H`） / `Space` + ドラッグ / 2本指スクロール** | 任意位置からのキャンバスパン移動（`Pan` モード中は要素の誤移動・誤クリックを完全抑止） |
| **ピンチ / ホイール** | カーソル位置基準のスムーズズーム |
| **下部キャプション / 結論シークエントのドラッグ** | 導出木全体の自由移動（シークエントにアンカーされたメモも自動追従） |
| **キャプション右端の `○` ポートドラッグ** | 定理を別の木の `sorry` ゴールへ適用接続（`.lean` 内の宣言順も自動整列） |
| **前提シークエントのドラッグ** | 部分木の切り離し配置（参照スタブ `◦ ⊢ φ` と破線リーダーで接続、ダブルクリックで復帰） |
| **空白キャンバスの右クリック** | クリック位置への新規定理作成（`New Theorem Here…`）・メモ追加・整列・Undo/Redo |
| **未完ゴール（`sorry`）のクリック / 右クリック / Inspector** | 推論規則の適用・独立定理としての切り出し・部分木の折りたたみ・`Reset to sorry` |
| **上部 `Board` / `Code` スイッチ（`⌘\` / `|` キー）** | ホワイトボード主軸（`Board`）とコード主軸（`Code`：中央に全高エディタ・右下にマップ）の切り替え |
| **キャンバス右上 `Fullscreen`（`\` キー）** | 左右ペインを一括開閉してホワイトボードを最大化（分割境界中央の `‹` / `›` タブまたは `E` / `B` で個別開閉） |
| **`Source` 内 `\to` + `Space`/`Tab`** | Lean 4 標準バックスラッシュ記法による論理・数学記号入力（`Inspector` や `New Theorem` モーダルでも有効、JIS `¥` キー対応） |
| **`Source` 内 `Ctrl + Space` / 自動補完 ・ `F2`（`Rename`）** | シークエント $\Gamma$ 連動コード補完 ・ 仮定／Workspace 横断の宣言リネーム（ボード配置引き継ぎ＆再検証） |
| **`Source` 内 `⌘/` ・ `Alt + ↑/↓` ・ `⌘↵` ・ `⌘S`** | コメントトグル ・ 未完ゴール／エラー順送り ・ 再検証（Elaborate） ・ クラウド保存＆検証 |
| **ガター `↗` ・ `F12` ・ `⌘ + クリック` ・ Inspector `↗` チップ** | インポート先ファイルまたは参照している定理の定義行・導出木へ直接ジャンプ（ファイル横断対応） |
| **上部 `?` ボタン（`?` キー）** | キーボードショートカット ＆ `\` 数式入力記法一覧リファレンスを開く |
| **`⌘Z` / `⌘⇧Z`（ヘッダー / 右クリックメニュー）** | 証明ステップ・レイアウト変更の Undo / Redo（エディタフォーカス時はテキスト編集のネイティブ Undo / Redo） |
| **右下 `OVERVIEW` / 左下 `METRICS`** | ミニマップの開閉 / エンジンパフォーマンス指標のオンデマンド表示 |

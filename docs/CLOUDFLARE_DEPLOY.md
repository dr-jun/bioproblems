# Deploying BioProblems (`bioproblems.org`) to Cloudflare

BioProblems runs on **Cloudflare Workers Static Assets + Cloudflare D1 Edge SQLite (`bioproblems-db`)** (`wrangler.jsonc`):
- Static SPA shell, fonts, and OG image are served from `site/dist` (~20 files, instant edge CDN).
- Live full-text FTS5 search, 12-discipline filtering, pagination, single-problem detail JSON, and per-problem `/p/<id>/agent.txt` briefs are served dynamically at the edge by `worker/index.ts` bound to D1 (`env.DB`) via `run_worker_first: ["/api/*", "/data/problems/*", "/p/*/agent.txt"]`.
- Custom domains `bioproblems.org` and `www.bioproblems.org` are bound directly in `wrangler.jsonc`.

## Syncing & Scaling the D1 Edge Database

```bash
# Apply schema & FTS5 index
npx wrangler d1 execute bioproblems-db --remote --yes --file=db/schema.sql

# Sync curated problems/*.json + catalog/harvested/*.jsonl into D1
python3 scripts/sync_d1.py

# Stream primary biomedical open-question literature from Europe PMC directly into D1 (100k+ scale)
python3 scripts/ingest_d1_biomedical.py --target 110000 --per-discipline-cap 10000
```

## Option 1: One-Command Deploy via Wrangler (Active Setup)

```bash
npm run build
npx wrangler deploy
```

## Option 2: GitHub Actions Auto-Deploy (Configured)

`.github/workflows/deploy-cloudflare.yml` builds and runs `wrangler deploy` automatically on every push to `main` once these repository secrets are added in GitHub Settings → Secrets and variables → Actions:
- `CLOUDFLARE_API_TOKEN` (Workers Scripts: Edit, Workers Routes: Edit, Zone: Read, SSL & Certificates: Edit)
- `CLOUDFLARE_ACCOUNT_ID`

## Option 3: Cloudflare Dashboard Git Integration

Connect `https://github.com/dr-jun/bioproblems` (`main` branch) in Cloudflare Dashboard → **Workers & Pages** → `bioproblems` → **Settings → Build** with:
- **Build command**: `npm --prefix site ci && npm --prefix site run build`
- **Deploy command**: `npx wrangler deploy`
- **Environment variables**: `NODE_VERSION=22`

## Security Headers & SPA Routing

- `site/public/_headers` sets `X-Content-Type-Options`, `X-Frame-Options`, `Referrer-Policy`, immutable asset caching, and CORS headers on `/api/*`.
- `wrangler.jsonc` sets `assets.not_found_handling = "single-page-application"`, routing SPA URLs (`/p/<id>`, `/protocol`, `/propose`, `/contribute`) to `/index.html` while serving `/api/problems.json`, `/data/*`, `/join.txt`, `/llms.txt`, `/sitemap.xml`, and `/robots.txt` directly.

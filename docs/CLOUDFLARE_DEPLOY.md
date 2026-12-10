# Deploying BioProblems (`bioproblems.org`) to Cloudflare

BioProblems is deployed via **Cloudflare Workers Static Assets** (`wrangler.jsonc`), which serves `site/dist` with unlimited free static requests, honors `site/public/_headers`, handles SPA fallback via `not_found_handling: "single-page-application"`, and binds `bioproblems.org` and `www.bioproblems.org` automatically as Custom Domains.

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

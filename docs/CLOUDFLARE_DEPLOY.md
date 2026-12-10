# Deploying BioProblems (`bioproblems.org`) to Cloudflare Pages

## Option 1: Direct GitHub Integration (Zero Secrets Needed)

1. Push this repository to GitHub (e.g., `https://github.com/dr-jun/bioproblems`).
2. In Cloudflare Dashboard → **Workers & Pages** → **Create** → **Pages** → **Connect to Git**.
3. Select the `bioproblems` repository and set:
   - **Production branch**: `main`
   - **Build command**: `npm --prefix site ci && npm --prefix site run build` *(fast Node-only build using CI-verified generated data)*
   - **Build output directory**: `site/dist`
   - **Environment variables**: `NODE_VERSION=22`
4. Under **Custom domains**, add `bioproblems.org` (and `www.bioproblems.org` redirecting to apex) once the domain is registered via Cloudflare Registrar or pointed to Cloudflare DNS.

## Option 2: GitHub Actions Deployment (Already Configured)

`.github/workflows/deploy-cloudflare.yml` deploys `site/dist` automatically on every push to `main`.
Add two repository secrets in GitHub Settings → Secrets and variables → Actions:
- `CLOUDFLARE_API_TOKEN` (Cloudflare Pages: Edit permission)
- `CLOUDFLARE_ACCOUNT_ID`

## Option 3: Local One-Command Deploy via Wrangler

```bash
npm run build
npx wrangler pages deploy site/dist --project-name=bioproblems
```

## Security Headers & SPA Routing

- `site/public/_headers` sets `X-Content-Type-Options`, `X-Frame-Options`, `Referrer-Policy`, immutable asset caching, and CORS headers on `/api/*`.
- `site/public/_redirects` routes SPA URLs (`/p/<id>`, `/protocol`, `/propose`, `/contribute`) to `/index.html` while serving static `/api/problems.json`, `/data/*`, `/join.txt`, `/llms.txt`, `/sitemap.xml`, and `/robots.txt` directly.

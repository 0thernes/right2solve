# Cost Model (`docs/cost-model.md`)

Estimated monthly infrastructure, domain, CI, and archival costs across traffic tiers (`P3.05`), using verified public unit prices checked **2026-12-04**. Zero database, zero paid third-party APIs, and zero runtime LLM inference calls exist.

## Unit Prices & Sources (Checked 2026-12-04)

| Component | Tier / Unit Price | Source & Notes |
|---|---|---|
| **Vercel Hobby Plan** | `$0.00 / month` (`100 GB` Fast Data Transfer/mo included; non-commercial personal research) | Vercel Pricing (`vercel.com/pricing`, checked 2026-12-04) |
| **Vercel Pro Plan** | `$20.00 / deploying seat / month` (includes `$20` flexible credit, `1 TB` Fast Data Transfer, `10M` Edge Requests; overages `$0.15/GB` transfer, `$2.00/1M` Edge Requests) | Vercel Pricing (`vercel.com/pricing`, checked 2026-12-04) |
| **Squarespace Domains (`.com`)** | `~$20.00 / year` (`~$1.67 / month` amortized standard `.com` renewal, excl. tax) | Squarespace Domains Pricing (`squarespace.com/domain-name-search`, checked 2026-12-04) |
| **GitHub Actions (Public Repo)** | `$0.00 / month` (unlimited minutes on standard GitHub-hosted Linux/Windows/macOS runners for public repositories) | GitHub Actions Billing Docs (`docs.github.com`, checked 2026-12-04) |
| **Zenodo & Software Heritage** | `$0.00 / month` (open scholarly DOI & SWHID archiving) | Zenodo / SWH open research infrastructure |
| **Database / Auth / Analytics / LLM APIs** | `$0.00 / month` (architecturally excluded — zero DB, zero accounts, zero runtime AI calls) | `docs/plan/02-requirements.md` Non-Goals |

## Monthly Cost by Scale Tier

Assumes compressed average response `~80 KB` across SSR/API/asset requests under `s-maxage=600` caching:

| Scale Tier (Monthly Pageviews / Requests) | Est. Egress | Hosting Plan | Estimated Monthly Total |
|---|---|---|---|
| **0 requests/mo (Idle / Pre-launch)** | `0 GB` | Vercel Hobby (`$0`) + `.com` amortized (`$1.67`) | **`~$1.67 / mo`** (`$20/yr` domain only) |
| **100 requests/mo** | `< 0.02 GB` | Vercel Hobby (`$0`) + `.com` (`$1.67`) | **`~$1.67 / mo`** |
| **10,000 requests/mo** | `~0.8 GB` | Vercel Hobby (`$0`, `<1%` of `100 GB`) + `.com` (`$1.67`) | **`~$1.67 / mo`** |
| **1,000,000 requests/mo (Viral / Heavy Load)** | `~80 GB` (fits Hobby `100 GB`, or Pro `1 TB` if commercial SLA needed) | Vercel Pro (`$20`, zero overages within `1 TB` & `10M` Edge Req) + `.com` (`$1.67`) | **`~$21.67 / mo`** *(or `$1.67 / mo` if within Hobby non-commercial limits; Pro triggers only at `> 70 GB` or commercial scaling)* |

**Budget Gate (`P3.G2`):** Fits comfortably inside the `<= $20/mo` operational baseline at idle, likely (`100`–`10k`), and pessimistic viral scale (`D03` Cloudflare Pages exit path lowers high-egress hosting back to `$0` if ever needed).

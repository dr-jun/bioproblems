import type {
  CatalogPayload,
  Lang,
  ProblemDetailRecord,
  ProblemIndexRecord,
  ProblemRecord,
  ProblemsPageResponse,
} from "@/types";

const detailCache = new Map<string, ProblemDetailRecord>();
const inflightDetails = new Map<string, Promise<ProblemDetailRecord>>();
const pageCache = new Map<string, ProblemsPageResponse>();

export interface ProblemQueryParams {
  q?: string;
  discipline?: string;
  tier?: string;
  status?: string;
  provenance?: string;
  sort?: "tier" | "difficulty" | "year" | "title";
  limit?: number;
  offset?: number;
}

export async function fetchBootstrapStats(): Promise<CatalogPayload> {
  const res = await fetch("/api/stats");
  if (res.ok) {
    return (await res.json()) as CatalogPayload;
  }
  const fallback = await fetch("/data/bootstrap.json");
  if (!fallback.ok) throw new Error(`HTTP ${res.status}`);
  return (await fallback.json()) as CatalogPayload;
}

export async function queryProblems(
  params: ProblemQueryParams,
  signal?: AbortSignal
): Promise<ProblemsPageResponse> {
  const sp = new URLSearchParams();
  if (params.q && params.q.trim()) sp.set("q", params.q.trim());
  if (params.discipline && params.discipline !== "all") sp.set("discipline", params.discipline);
  if (params.tier && params.tier !== "all") sp.set("tier", params.tier);
  if (params.status && params.status !== "all") sp.set("status", params.status);
  if (params.provenance && params.provenance !== "all") sp.set("provenance", params.provenance);
  if (params.sort && params.sort !== "tier") sp.set("sort", params.sort);
  sp.set("limit", String(params.limit ?? 30));
  sp.set("offset", String(params.offset ?? 0));

  const qs = sp.toString();
  const cached = pageCache.get(qs);
  if (cached) return cached;

  const res = await fetch(`/api/problems?${qs}`, { signal });
  if (!res.ok) throw new Error(`HTTP ${res.status}`);
  const data = (await res.json()) as ProblemsPageResponse;
  if (pageCache.size > 120) {
    const firstKey = pageCache.keys().next().value;
    if (firstKey !== undefined) pageCache.delete(firstKey);
  }
  pageCache.set(qs, data);
  return data;
}

export async function fetchProblemDetail(problemId: string): Promise<ProblemDetailRecord> {
  const cached = detailCache.get(problemId);
  if (cached) return cached;

  let promise = inflightDetails.get(problemId);
  if (!promise) {
    promise = fetch(`/api/problems/${encodeURIComponent(problemId)}`)
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json() as Promise<ProblemDetailRecord>;
      })
      .then((data) => {
        if (detailCache.size > 300) {
          const firstKey = detailCache.keys().next().value;
          if (firstKey !== undefined) detailCache.delete(firstKey);
        }
        detailCache.set(problemId, data);
        inflightDetails.delete(problemId);
        return data;
      })
      .catch((err) => {
        inflightDetails.delete(problemId);
        throw err;
      });
    inflightDetails.set(problemId, promise);
  }
  return promise;
}

export function getCachedProblemDetail(problemId: string): ProblemDetailRecord | null {
  return detailCache.get(problemId) || null;
}

export function displayTitle(
  p: Pick<ProblemIndexRecord | ProblemRecord, "title" | "title_ko">,
  lang: Lang,
  discKo?: string
): string {
  if (lang === "ko") {
    if (p.title_ko) return p.title_ko;
    return discKo ? `[${discKo}] ${p.title}` : p.title;
  }
  return p.title;
}

export function displayBio(
  p: Pick<ProblemIndexRecord | ProblemRecord, "biological_context" | "biological_context_ko">,
  lang: Lang
): string {
  if (lang === "ko") {
    return p.biological_context_ko || p.biological_context;
  }
  return p.biological_context;
}

export function displayOpenQuestion(
  p: Pick<ProblemIndexRecord | ProblemRecord, "open_question" | "open_question_ko">,
  lang: Lang
): string {
  if (lang === "ko") {
    return p.open_question_ko || p.open_question;
  }
  return p.open_question;
}

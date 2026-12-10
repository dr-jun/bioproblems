import type { Lang, ProblemDetailRecord, ProblemIndexRecord, ProblemRecord } from "@/types";

const shardCache = new Map<string, Record<string, ProblemDetailRecord>>();
const inflightShards = new Map<string, Promise<Record<string, ProblemDetailRecord>>>();

export function fnv1aShard(problemId: string): string {
  const bytes = new TextEncoder().encode(problemId);
  let h = 0x811c9dc5;
  for (let i = 0; i < bytes.length; i++) {
    h ^= bytes[i];
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return (h & 0xff).toString(16).padStart(2, "0");
}

export async function fetchProblemDetail(problemId: string): Promise<ProblemDetailRecord> {
  const shardHex = fnv1aShard(problemId);
  const cachedShard = shardCache.get(shardHex);
  if (cachedShard) {
    const hit = cachedShard[problemId];
    if (!hit) throw new Error(`Problem not found: ${problemId}`);
    return hit;
  }

  let promise = inflightShards.get(shardHex);
  if (!promise) {
    promise = fetch(`/data/shards/${shardHex}.json`)
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json() as Promise<Record<string, ProblemDetailRecord>>;
      })
      .then((data) => {
        shardCache.set(shardHex, data);
        inflightShards.delete(shardHex);
        return data;
      })
      .catch((err) => {
        inflightShards.delete(shardHex);
        throw err;
      });
    inflightShards.set(shardHex, promise);
  }

  const shard = await promise;
  const record = shard[problemId];
  if (!record) throw new Error(`Problem not found: ${problemId}`);
  return record;
}

export function getCachedProblemDetail(problemId: string): ProblemDetailRecord | null {
  const shard = shardCache.get(fnv1aShard(problemId));
  return shard ? shard[problemId] || null : null;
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

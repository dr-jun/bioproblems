import { useEffect, useMemo, useRef, useState } from "react";
import { ArrowRight, Search, X } from "lucide-react";
import type { CatalogPayload, Lang, ProblemIndexRecord } from "@/types";
import { displayTitle, queryProblems } from "@/lib/problemLoader";
import { DisciplineIcon, TierPill } from "./ui/tier-pill";
import { cn } from "@/lib/utils";

export function CommandPalette({
  open,
  catalog,
  lang,
  onClose,
  onSelectProblem,
  onSelectDiscipline,
}: {
  open: boolean;
  catalog: CatalogPayload;
  lang: Lang;
  onClose: () => void;
  onSelectProblem: (id: string) => void;
  onSelectDiscipline: (discId: string) => void;
}) {
  const [q, setQ] = useState("");
  const [cursor, setCursor] = useState(0);
  const [matchedProblems, setMatchedProblems] = useState<ProblemIndexRecord[]>([]);
  const [searching, setSearching] = useState(false);
  const inputRef = useRef<HTMLInputElement>(null);

  const discMap = useMemo(
    () => new Map(catalog.disciplines.map((d) => [d.id, d])),
    [catalog.disciplines]
  );

  useEffect(() => {
    if (open) {
      setQ("");
      setCursor(0);
      setTimeout(() => inputRef.current?.focus(), 10);
    }
  }, [open]);

  useEffect(() => {
    if (!open) return;
    const ctrl = new AbortController();
    const timer = window.setTimeout(() => {
      setSearching(true);
      queryProblems({ q, limit: 12, offset: 0 }, ctrl.signal)
        .then((res) => {
          setMatchedProblems(res.items);
          setSearching(false);
        })
        .catch(() => {
          if (!ctrl.signal.aborted) setSearching(false);
        });
    }, q.trim() ? 140 : 0);
    return () => {
      window.clearTimeout(timer);
      ctrl.abort();
    };
  }, [open, q]);

  const results = useMemo(() => {
    const term = q.trim().toLowerCase();
    const matchedDiscs = term
      ? catalog.disciplines.filter((d) =>
          `${d.id} ${d.en} ${d.ko} ${d.summary_en} ${d.summary_ko}`
            .toLowerCase()
            .includes(term)
        )
      : [];

    return { matchedProblems, matchedDiscs };
  }, [catalog.disciplines, matchedProblems, q]);

  const flatCount = results.matchedDiscs.length + results.matchedProblems.length;

  useEffect(() => {
    setCursor(0);
  }, [q]);

  if (!open) return null;

  const activate = (idx: number) => {
    if (idx < results.matchedDiscs.length) {
      onSelectDiscipline(results.matchedDiscs[idx].id);
      onClose();
      return;
    }
    const prob = results.matchedProblems[idx - results.matchedDiscs.length];
    if (prob) {
      onSelectProblem(prob.id);
      onClose();
    }
  };

  return (
    <div
      className="fixed inset-0 z-50 flex items-start justify-center bg-black/55 px-4 pt-[12vh] backdrop-blur-[2px]"
      onClick={onClose}
      role="dialog"
      aria-modal="true"
      aria-label={lang === "ko" ? "난제 빠른 검색" : "Quick biomedical search"}
    >
      <div
        className="bg-popover text-popover-foreground animate-float-in w-full max-w-2xl overflow-hidden rounded-xl"
        onClick={(e) => e.stopPropagation()}
        onKeyDown={(e) => {
          if (e.key === "Escape") onClose();
          if (e.key === "ArrowDown") {
            e.preventDefault();
            setCursor((c) => (flatCount ? (c + 1) % flatCount : 0));
          }
          if (e.key === "ArrowUp") {
            e.preventDefault();
            setCursor((c) => (flatCount ? (c - 1 + flatCount) % flatCount : 0));
          }
          if (e.key === "Enter" && flatCount > 0) {
            e.preventDefault();
            activate(cursor);
          }
        }}
      >
        <div className="flex h-12 items-center gap-2.5 border-b border-border/70 px-3.5">
          <Search className="size-4 shrink-0 text-muted-foreground" />
          <input
            ref={inputRef}
            value={q}
            onChange={(e) => setQ(e.target.value)}
            placeholder={
              lang === "ko"
                ? "질환, 생물학 메커니즘, 방정식, arXiv/DOI, 분과 검색..."
                : "Jump to disease, mechanism, equation, arXiv/DOI, or discipline..."
            }
            className="w-full bg-transparent text-[13.5px] text-foreground placeholder:text-muted-foreground outline-none"
          />
          <button
            type="button"
            onClick={onClose}
            aria-label="Close"
            className="rounded-md p-1 text-muted-foreground hover:bg-accent hover:text-foreground cursor-pointer"
          >
            <X className="size-4" />
          </button>
        </div>

        <div className="scrollbar-thin max-h-[58vh] overflow-y-auto p-2">
          {results.matchedDiscs.length > 0 && (
            <div className="mb-2">
              <div className="px-2 py-1 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
                {lang === "ko" ? "분과 필터" : "Disciplines"}
              </div>
              {results.matchedDiscs.map((d, idx) => (
                <button
                  key={d.id}
                  type="button"
                  onMouseEnter={() => setCursor(idx)}
                  onClick={() => activate(idx)}
                  className={cn(
                    "flex w-full items-center gap-2.5 rounded-md px-2.5 py-2 text-left text-[13px] transition-colors cursor-pointer",
                    cursor === idx ? "glass-chosen text-foreground" : "text-foreground/85 hover:bg-accent"
                  )}
                >
                  <DisciplineIcon id={d.id} className="text-muted-foreground" />
                  <span className="font-medium">{lang === "ko" ? d.ko : d.en}</span>
                  <span className="truncate text-[12px] text-muted-foreground">
                    {lang === "ko" ? d.summary_ko : d.summary_en}
                  </span>
                  <span className="ml-auto font-mono text-[11px] text-muted-foreground tabular-nums">
                    {catalog.stats.by_discipline[d.id] || 0}
                  </span>
                </button>
              ))}
            </div>
          )}

          <div>
            <div className="px-2 py-1 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
              {searching
                ? lang === "ko"
                  ? "D1 엣지 검색 중..."
                  : "Searching D1 edge index..."
                : lang === "ko"
                  ? `바이오 난제 (${results.matchedProblems.length})`
                  : `Biomedical Problems (${results.matchedProblems.length})`}
            </div>
            {results.matchedProblems.length === 0 ? (
              <div className="px-3 py-8 text-center text-[13px] text-muted-foreground">
                {lang === "ko" ? "일치하는 난제가 없습니다." : "No matching biomedical problems."}
              </div>
            ) : (
              results.matchedProblems.map((p, idx) => {
                const flatIdx = results.matchedDiscs.length + idx;
                const d = discMap.get(p.discipline);
                return (
                  <button
                    key={p.id}
                    type="button"
                    onMouseEnter={() => setCursor(flatIdx)}
                    onClick={() => activate(flatIdx)}
                    className={cn(
                      "flex w-full items-center gap-2.5 rounded-md px-2.5 py-2 text-left transition-colors cursor-pointer",
                      cursor === flatIdx
                        ? "glass-chosen text-foreground"
                        : "text-foreground/85 hover:bg-accent"
                    )}
                  >
                    <span
                      aria-hidden="true"
                      className="size-2 shrink-0 rounded-full"
                      style={{ backgroundColor: d?.accent || "var(--muted-foreground)" }}
                    />
                    <div className="min-w-0 flex-1">
                      <div className="truncate text-[13px] font-medium">
                        {displayTitle(p, lang, d?.ko)}
                      </div>
                      <div className="truncate text-[11.5px] text-muted-foreground">
                        {d ? (lang === "ko" ? d.ko : d.en) : p.discipline} ·{" "}
                        {p.source.arxiv
                          ? `arXiv:${p.source.arxiv}`
                          : p.source.doi
                            ? `DOI:${p.source.doi}`
                            : p.source.citation || p.source.target_ref}
                      </div>
                    </div>
                    <TierPill tier={p.verification_tier} lang={lang} />
                    <ArrowRight className="size-3.5 shrink-0 text-muted-foreground" />
                  </button>
                );
              })
            )}
          </div>
        </div>

        <div className="flex items-center justify-between border-t border-border/70 px-3.5 py-2 text-[11px] text-muted-foreground">
          <span>
            {lang === "ko" ? "↑↓ 이동 · Enter 열기 · Esc 닫기" : "↑↓ navigate · Enter open · Esc close"}
          </span>
          <span className="font-mono">bioproblems.org</span>
        </div>
      </div>
    </div>
  );
}

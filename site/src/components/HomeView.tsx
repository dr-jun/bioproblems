import { useEffect, useMemo, useRef, useState } from "react";
import {
  ArrowRight,
  BookOpen,
  CheckCircle2,
  ChevronLeft,
  ChevronRight,
  Columns2,
  ExternalLink,
  FilePlus2,
  Filter,
  LayoutGrid,
  Microscope,
  Quote,
  RotateCcw,
  Search,
  SlidersHorizontal,
  Terminal,
} from "lucide-react";
import type {
  CatalogPayload,
  Lang,
  ProblemDetailRecord,
  ProblemIndexRecord,
  ProblemRecord,
  ProblemStatus,
  ProvenanceKind,
  VerificationTier,
} from "@/types";
import { provenanceLabel, statusLabel, tierDescription, tierLabel, UI_TEXT } from "@/i18n";
import {
  displayBio,
  displayOpenQuestion,
  displayTitle,
  fetchProblemDetail,
  getCachedProblemDetail,
  queryProblems,
} from "@/lib/problemLoader";
import { cn } from "@/lib/utils";
import { Panel, PanelRow } from "./ui/panel";
import { Tag } from "./ui/tag";
import { Button, ButtonLink } from "./ui/button";
import {
  DisciplineIcon,
  DisciplinePill,
  ProvenancePill,
  StatusPill,
  TierPill,
} from "./ui/tier-pill";
import { ReductionTree } from "./ReductionTree";
import { CitationModal } from "./CitationModal";

type SortKey = "tier" | "difficulty" | "year" | "title";
type LayoutMode = "split" | "grid";

const PAGE_SIZE = 30;

interface HomeViewProps {
  catalog: CatalogPayload;
  lang: Lang;
  initialDiscipline?: string;
  onSelectProblem: (id: string) => void;
  onOpenAtlas: () => void;
  onOpenBiologists: () => void;
  onOpenPropose: () => void;
}

export function HomeView({
  catalog,
  lang,
  initialDiscipline = "all",
  onSelectProblem,
  onOpenAtlas,
  onOpenBiologists,
  onOpenPropose,
}: HomeViewProps) {
  const t = UI_TEXT[lang];
  const [selectedDisc, setSelectedDisc] = useState<string>(initialDiscipline);
  const [selectedStatus, setSelectedStatus] = useState<string>("all");
  const [selectedTier, setSelectedTier] = useState<string>("all");
  const [selectedProv, setSelectedProv] = useState<string>("all");
  const [query, setQuery] = useState("");
  const [sortBy, setSortBy] = useState<SortKey>("tier");
  const [layoutMode, setLayoutMode] = useState<LayoutMode>("split");
  const [mobileRailOpen, setMobileRailOpen] = useState(false);
  const [previewId, setPreviewId] = useState<string | null>(null);
  const [previewDetail, setPreviewDetail] = useState<ProblemDetailRecord | null>(null);
  const [citeProblem, setCiteProblem] = useState<ProblemRecord | ProblemIndexRecord | null>(null);
  const [page, setPage] = useState(1);
  const [pageItems, setPageItems] = useState<ProblemIndexRecord[]>([]);
  const [totalMatches, setTotalMatches] = useState<number>(catalog.stats.total);
  const [loadingPage, setLoadingPage] = useState<boolean>(true);
  const streamRef = useRef<HTMLDivElement>(null);

  useEffect(() => {
    setSelectedDisc(initialDiscipline);
  }, [initialDiscipline]);

  useEffect(() => {
    setPage(1);
  }, [selectedDisc, selectedStatus, selectedTier, selectedProv, query, sortBy]);

  const discMap = useMemo(
    () => new Map(catalog.disciplines.map((d) => [d.id, d])),
    [catalog.disciplines]
  );

  const l1ByDisc = useMemo(() => {
    const counts: Record<string, number> = {};
    for (const row of catalog.stats.discipline_matrix || []) {
      counts[row.id] = row.l1;
    }
    return counts;
  }, [catalog.stats.discipline_matrix]);

  useEffect(() => {
    const ctrl = new AbortController();
    const delay = query.trim() ? 180 : 0;
    const timer = window.setTimeout(() => {
      setLoadingPage(true);
      queryProblems(
        {
          q: query,
          discipline: selectedDisc,
          tier: selectedTier,
          status: selectedStatus,
          provenance: selectedProv,
          sort: sortBy,
          limit: PAGE_SIZE,
          offset: (page - 1) * PAGE_SIZE,
        },
        ctrl.signal
      )
        .then((res) => {
          setPageItems(res.items);
          setTotalMatches(res.total);
          setLoadingPage(false);
        })
        .catch(() => {
          if (!ctrl.signal.aborted) setLoadingPage(false);
        });
    }, delay);
    return () => {
      window.clearTimeout(timer);
      ctrl.abort();
    };
  }, [selectedDisc, selectedStatus, selectedTier, selectedProv, query, sortBy, page]);

  const totalPages = Math.max(1, Math.ceil(totalMatches / PAGE_SIZE));
  const safePage = Math.min(page, totalPages);
  const pageStart = (safePage - 1) * PAGE_SIZE;

  const goToPage = (next: number) => {
    const clamped = Math.max(1, Math.min(totalPages, next));
    setPage(clamped);
    streamRef.current?.scrollTo({ top: 0, behavior: "smooth" });
  };

  const activePreview = useMemo(() => {
    if (pageItems.length === 0) return null;
    return pageItems.find((p) => p.id === previewId) || pageItems[0];
  }, [pageItems, previewId]);

  useEffect(() => {
    if (!activePreview) {
      setPreviewDetail(null);
      return;
    }
    const cached = getCachedProblemDetail(activePreview.id);
    if (cached) {
      setPreviewDetail(cached);
      return;
    }
    let cancelled = false;
    setPreviewDetail(null);
    fetchProblemDetail(activePreview.id)
      .then((rec) => {
        if (!cancelled) setPreviewDetail(rec);
      })
      .catch(() => {
        // fallback cleanly to index summary
      });
    return () => {
      cancelled = true;
    };
  }, [activePreview]);

  const hydratedPreview =
    previewDetail && activePreview && previewDetail.id === activePreview.id
      ? previewDetail
      : null;

  const activeDiscObj = selectedDisc !== "all" ? discMap.get(selectedDisc) : null;
  const hasFilters =
    selectedDisc !== "all" ||
    selectedStatus !== "all" ||
    selectedTier !== "all" ||
    selectedProv !== "all" ||
    query.trim().length > 0;

  const resetAll = () => {
    setSelectedDisc("all");
    setSelectedStatus("all");
    setSelectedTier("all");
    setSelectedProv("all");
    setQuery("");
  };

  const handleCardSelect = (p: ProblemIndexRecord) => {
    if (layoutMode === "split" && window.innerWidth >= 1280) {
      setPreviewId(p.id);
    } else {
      onSelectProblem(p.id);
    }
  };

  const railContent = (
    <div className="scrollbar-thin flex flex-1 flex-col gap-4 overflow-y-auto p-2">
      {/* Flat, equal 12 biomedical disciplines */}
      <div>
        <div className="mb-1 flex items-center justify-between px-2 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
          <span>{lang === "ko" ? "12개 의생명 분과" : "12 Disciplines"}</span>
          <button
            type="button"
            onClick={onOpenAtlas}
            className="text-[10.5px] font-normal text-link hover:underline cursor-pointer"
          >
            {lang === "ko" ? "아틀라스 ↗" : "Atlas ↗"}
          </button>
        </div>

        <div className="space-y-0.5">
          <PanelRow
            chosen={selectedDisc === "all"}
            onClick={() => {
              setSelectedDisc("all");
              setMobileRailOpen(false);
            }}
          >
            <LayoutGrid className="size-3.5" />
            <span className="mr-auto truncate">{t.allDisciplines}</span>
            <span className="font-mono text-[11px] text-muted-foreground tabular-nums">
              {catalog.stats.total.toLocaleString()}
            </span>
          </PanelRow>

          {catalog.disciplines.map((d) => {
            const total = catalog.stats.by_discipline[d.id] || 0;
            const l1 = l1ByDisc[d.id] || 0;
            return (
              <PanelRow
                key={d.id}
                chosen={selectedDisc === d.id}
                title={lang === "ko" ? d.summary_ko : d.summary_en}
                onClick={() => {
                  setSelectedDisc(d.id);
                  setMobileRailOpen(false);
                }}
              >
                <span style={{ color: d.accent }} className="flex shrink-0 items-center">
                  <DisciplineIcon id={d.id} className="size-3.5" />
                </span>
                <span className="mr-auto truncate">{lang === "ko" ? d.ko : d.en}</span>
                <span className="flex items-center gap-1.5 font-mono text-[10.5px] text-muted-foreground tabular-nums">
                  {l1 > 0 && (
                    <span
                      title={`${l1}/${total} ${tierLabel("L1-lean", lang)}`}
                      className="size-1.5 rounded-full"
                      style={{ backgroundColor: "var(--tier-l1)" }}
                    />
                  )}
                  {total.toLocaleString()}
                </span>
              </PanelRow>
            );
          })}
        </div>
      </div>

      {/* Verification type lens */}
      <div className="border-t border-border/60 pt-3">
        <div className="mb-1 px-2 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
          {lang === "ko" ? "검증 유형" : "Verification Type"}
        </div>
        <div className="space-y-0.5">
          {(["all", "L1-lean", "L2-certified", "L3-reduction", "open"] as const).map((tier) => (
            <PanelRow
              key={tier}
              chosen={selectedTier === tier}
              title={
                tier === "all"
                  ? lang === "ko"
                    ? "모든 검증 유형의 난제를 표시합니다."
                    : "Show problems across all verification types."
                  : tierDescription(tier, lang)
              }
              onClick={() => {
                setSelectedTier(tier);
                setMobileRailOpen(false);
              }}
            >
              <span
                aria-hidden="true"
                className="size-1.5 shrink-0 rounded-full"
                style={{
                  backgroundColor:
                    tier === "L1-lean"
                      ? "var(--tier-l1)"
                      : tier === "L2-certified"
                        ? "var(--tier-l2)"
                        : tier === "L3-reduction"
                          ? "var(--tier-l3)"
                          : "var(--muted-foreground)",
                }}
              />
              <span className="mr-auto truncate">
                {tier === "all" ? t.filterTierAll : tierLabel(tier, lang)}
              </span>
              <span className="font-mono text-[11px] text-muted-foreground tabular-nums">
                {(tier === "all" ? catalog.stats.total : catalog.stats.by_tier[tier] || 0).toLocaleString()}
              </span>
            </PanelRow>
          ))}
        </div>
      </div>

      {/* Status & provenance lenses */}
      <div className="border-t border-border/60 pt-3">
        <div className="mb-1 px-2 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
          {lang === "ko" ? "연구 상태" : "Research Status"}
        </div>
        <div className="grid grid-cols-2 gap-1 px-1">
          {(["all", "verified", "partial", "open", "disproved"] as const).map((st) => (
            <button
              key={st}
              type="button"
              onClick={() => setSelectedStatus(st)}
              className={cn(
                "h-7 rounded-md px-2 text-left text-[11.5px] transition-colors outline-none cursor-pointer",
                selectedStatus === st
                  ? "glass-chosen font-medium text-foreground"
                  : "text-muted-foreground hover:bg-accent hover:text-foreground"
              )}
            >
              {st === "all" ? (lang === "ko" ? "전체" : "All") : statusLabel(st, lang)}
            </button>
          ))}
        </div>
      </div>

      <div className="border-t border-border/60 pt-3">
        <div className="mb-1 px-2 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
          {lang === "ko" ? "증명 출처" : "Provenance"}
        </div>
        <div className="space-y-0.5">
          {(["all", "original", "independent_verification", "seed_open"] as const).map((pk) => (
            <PanelRow
              key={pk}
              chosen={selectedProv === pk}
              onClick={() => setSelectedProv(pk)}
            >
              <span className="mr-auto truncate">
                {pk === "all" ? t.filterProvAll : provenanceLabel(pk, lang)}
              </span>
            </PanelRow>
          ))}
        </div>
      </div>

      {/* Machine-readable API & Agent endpoints */}
      <div className="mt-auto border-t border-border/60 pt-3 px-1">
        <div className="mb-1.5 px-1 text-[10.5px] font-medium tracking-wider text-muted-foreground uppercase">
          {lang === "ko" ? "에이전트 · 공개 API" : "Agents & Open API"}
        </div>
        <div className="grid grid-cols-2 gap-1 font-mono text-[11px]">
          <a
            href="/api/problems?limit=30"
            target="_blank"
            rel="noreferrer"
            className="flex items-center gap-1 rounded-md px-2 py-1.5 text-muted-foreground transition-colors hover:bg-accent hover:text-foreground"
          >
            <Terminal className="size-3" />
            <span>JSON API</span>
          </a>
          <a
            href="/join.txt"
            target="_blank"
            rel="noreferrer"
            className="flex items-center gap-1 rounded-md px-2 py-1.5 text-muted-foreground transition-colors hover:bg-accent hover:text-foreground"
          >
            <ExternalLink className="size-3" />
            <span>join.txt</span>
          </a>
          <a
            href="/llms.txt"
            target="_blank"
            rel="noreferrer"
            className="flex items-center gap-1 rounded-md px-2 py-1.5 text-muted-foreground transition-colors hover:bg-accent hover:text-foreground"
          >
            <ExternalLink className="size-3" />
            <span>llms.txt</span>
          </a>
          <a
            href={catalog.site.repoUrl}
            target="_blank"
            rel="noreferrer"
            className="flex items-center gap-1 rounded-md px-2 py-1.5 text-muted-foreground transition-colors hover:bg-accent hover:text-foreground"
          >
            <ExternalLink className="size-3" />
            <span>GitHub</span>
          </a>
        </div>
      </div>
    </div>
  );

  return (
    <main className="mx-auto max-w-[1480px] px-3 py-3.5 sm:px-4">
      {/* Compact BioProblems Context Strip */}
      <div className="mb-3 flex flex-wrap items-center justify-between gap-2 px-0.5">
        <div className="flex min-w-0 items-center gap-2.5">
          <h1 className="truncate text-[17px] font-semibold tracking-tight text-foreground sm:text-[18px]">
            {catalog.site.name}
          </h1>
          <span className="hidden text-[12.5px] text-muted-foreground lg:inline">
            {lang === "ko"
              ? "— 12개 의생명 분과의 논문 기반 미해결 난제 · 생물학 메커니즘 ↔ Lean 4 기계검증"
              : "— Paper-anchored biological mechanisms paired with Lean 4 proofs & reduction trees"}
          </span>
        </div>

        <div className="flex items-center gap-1.5">
          <Button
            variant="outline"
            size="sm"
            onClick={() => setMobileRailOpen((v) => !v)}
            className="lg:hidden"
          >
            <Filter className="size-3.5" />
            <span>{lang === "ko" ? "분과·필터" : "Disciplines"}</span>
          </Button>

          <div
            data-slot="tabs-list"
            data-variant="default"
            className="hidden h-7.5 items-center rounded-md bg-muted p-0.5 xl:inline-flex"
            role="group"
            aria-label="Workbench layout"
          >
            <button
              type="button"
              data-slot="tabs-trigger"
              data-active={layoutMode === "split" ? "" : "false"}
              onClick={() => setLayoutMode("split")}
              className={cn(
                "inline-flex h-6.5 items-center gap-1 rounded-[5px] border border-transparent px-2 text-[11.5px] cursor-pointer",
                layoutMode === "split" ? "text-foreground" : "text-muted-foreground hover:text-foreground"
              )}
            >
              <Columns2 className="size-3" />
              <span>{lang === "ko" ? "분할 벤치" : "Split Bench"}</span>
            </button>
            <button
              type="button"
              data-slot="tabs-trigger"
              data-active={layoutMode === "grid" ? "" : "false"}
              onClick={() => setLayoutMode("grid")}
              className={cn(
                "inline-flex h-6.5 items-center gap-1 rounded-[5px] border border-transparent px-2 text-[11.5px] cursor-pointer",
                layoutMode === "grid" ? "text-foreground" : "text-muted-foreground hover:text-foreground"
              )}
            >
              <LayoutGrid className="size-3" />
              <span>{lang === "ko" ? "카드 그리드" : "Grid"}</span>
            </button>
          </div>
        </div>
      </div>

      {/* For Biologists & Clinicians Callout Banner */}
      <section
        aria-label={lang === "ko" ? "생물학자·임상의 참여 가이드" : "For Biologists & Clinicians"}
        className="glass-panel mb-3 flex flex-wrap items-center justify-between gap-2.5 rounded-xl px-3.5 py-2.5"
      >
        <div className="flex min-w-0 flex-1 items-start gap-2.5 sm:items-center">
          <span
            className="glass-control mt-0.5 flex size-7 shrink-0 items-center justify-center rounded-lg sm:mt-0"
            style={{ color: "var(--brand)" }}
          >
            <Microscope className="size-3.5" />
          </span>
          <div className="min-w-0 text-[12.5px] leading-snug text-muted-foreground">
            <span className="font-semibold text-foreground">
              {lang === "ko" ? "생물학자·임상의 참여 가이드" : "For Biologists & Clinicians"}
            </span>
            <span className="ml-2 inline-flex items-center rounded-md bg-secondary px-1.5 py-0.5 font-mono text-[10.5px] font-medium text-foreground">
              {lang === "ko" ? "Lean 4 불필요" : "No Lean 4 required"}
            </span>
            <span className="mt-0.5 block sm:mt-0 sm:ml-2 sm:inline">
              {lang === "ko"
                ? "브라우저 폼(/propose)이나 GitHub Issue로 3단계 만에 논문 기반 난제를 제안·검토하세요. 기계검증 수리 명제(L1/L2)와 wet-lab·임상 가설(L3)을 분리해 다룹니다(MIT + CC-BY-4.0)."
                : "Propose or audit paper-anchored problems in 3 steps via /propose or GitHub Issues — machine-checked math (L1 Lean 4, L2 SymPy) stays cleanly separated from wet-lab & clinical hypotheses (L3 roadmaps). MIT + CC-BY-4.0."}
            </span>
          </div>
        </div>
        <div className="flex shrink-0 items-center gap-1.5">
          <Button variant="secondary" size="sm" onClick={onOpenBiologists}>
            <span>{lang === "ko" ? "가이드 보기" : "Read Guide"}</span>
            <ArrowRight className="size-3.5" />
          </Button>
          <Button variant="outline" size="sm" onClick={onOpenPropose}>
            <FilePlus2 className="size-3.5" />
            <span>{lang === "ko" ? "난제 제안" : "Propose"}</span>
          </Button>
        </div>
      </section>

      {/* Mobile collapsible discipline & filter drawer */}
      {mobileRailOpen && (
        <Panel
          title={lang === "ko" ? "12개 분과 및 필터" : "Disciplines & Filters"}
          onClose={() => setMobileRailOpen(false)}
          className="mb-3 max-h-[60vh] lg:hidden"
        >
          {railContent}
        </Panel>
      )}

      {/* 3-Zone Solid Glass Workbench */}
      <div
        className={cn(
          "grid grid-cols-1 gap-3 lg:grid-cols-[248px_minmax(0,1fr)]",
          layoutMode === "split" && "xl:grid-cols-[248px_minmax(0,1.06fr)_minmax(0,0.94fr)]"
        )}
      >
        {/* Left Instrument Rail */}
        <Panel
          title={lang === "ko" ? "바이오 네비게이터" : "Bio Navigator"}
          className="hidden lg:sticky lg:top-[4.5rem] lg:flex lg:h-[calc(100vh-5.75rem)]"
        >
          {railContent}
        </Panel>

        {/* Center Catalog Stream */}
        <Panel
          title={lang === "ko" ? "난제 인덱스" : "Problem Stream"}
          bar={
            <div className="flex w-full items-center gap-2 pr-1">
              <div className="relative flex-1">
                <Search className="pointer-events-none absolute left-2.5 top-1/2 size-3.5 -translate-y-1/2 text-muted-foreground" />
                <input
                  data-slot="input"
                  type="search"
                  value={query}
                  onChange={(e) => setQuery(e.target.value)}
                  placeholder={t.searchPlaceholder}
                  className="h-7 w-full rounded-md border pl-8 pr-2.5 text-[12.5px] text-foreground placeholder:text-muted-foreground outline-none"
                />
              </div>
              <div className="flex shrink-0 items-center gap-1">
                <SlidersHorizontal className="hidden size-3 text-muted-foreground sm:inline" />
                <select
                  data-slot="native-select"
                  value={sortBy}
                  onChange={(e) => setSortBy(e.target.value as SortKey)}
                  aria-label="Sort problems"
                  className="h-7 rounded-md border px-2 text-[11.5px] text-foreground outline-none cursor-pointer"
                >
                  <option value="tier">{lang === "ko" ? "검증순" : "Verification"}</option>
                  <option value="difficulty">{lang === "ko" ? "난이도순" : "Difficulty"}</option>
                  <option value="year">{lang === "ko" ? "최신 논문순" : "Newest"}</option>
                  <option value="title">{lang === "ko" ? "이름순" : "Title"}</option>
                </select>
              </div>
              <span className="hidden shrink-0 font-mono text-[11px] text-muted-foreground tabular-nums sm:inline">
                {totalMatches.toLocaleString()}/{catalog.stats.total.toLocaleString()}
              </span>
            </div>
          }
          className={cn(
            layoutMode === "split" && "xl:h-[calc(100vh-5.75rem)]"
          )}
        >
          {/* Active filters & discipline scope bar */}
          {(hasFilters || activeDiscObj) && (
            <div className="border-b border-border/60 px-3 py-2">
              {activeDiscObj && (
                <div className="mb-1.5 flex items-center gap-2 text-[12px]">
                  <span style={{ color: activeDiscObj.accent }}>
                    <DisciplineIcon id={activeDiscObj.id} className="size-3.5" />
                  </span>
                  <strong className="font-medium text-foreground">
                    {lang === "ko" ? activeDiscObj.ko : activeDiscObj.en}
                  </strong>
                  <span className="truncate text-muted-foreground">
                    {lang === "ko" ? activeDiscObj.summary_ko : activeDiscObj.summary_en}
                  </span>
                </div>
              )}
              {hasFilters && (
                <div className="flex flex-wrap items-center gap-1.5">
                  {selectedDisc !== "all" && activeDiscObj && (
                    <Tag onRemove={() => setSelectedDisc("all")}>
                      {lang === "ko" ? activeDiscObj.ko : activeDiscObj.en}
                    </Tag>
                  )}
                  {selectedTier !== "all" && (
                    <Tag onRemove={() => setSelectedTier("all")}>
                      {tierLabel(selectedTier as VerificationTier, lang)}
                    </Tag>
                  )}
                  {selectedStatus !== "all" && (
                    <Tag onRemove={() => setSelectedStatus("all")}>
                      {statusLabel(selectedStatus as ProblemStatus, lang)}
                    </Tag>
                  )}
                  {selectedProv !== "all" && (
                    <Tag onRemove={() => setSelectedProv("all")}>
                      {provenanceLabel(selectedProv as ProvenanceKind, lang)}
                    </Tag>
                  )}
                  {query.trim() && (
                    <Tag onRemove={() => setQuery("")}>“{query.trim()}”</Tag>
                  )}
                  <button
                    type="button"
                    onClick={resetAll}
                    className="ml-auto inline-flex items-center gap-1 text-[11.5px] text-muted-foreground hover:text-foreground cursor-pointer"
                  >
                    <RotateCcw className="size-3" />
                    <span>{t.clearFilters}</span>
                  </button>
                </div>
              )}
            </div>
          )}

          {/* Problems stream */}
          <div ref={streamRef} className="scrollbar-thin flex-1 overflow-y-auto p-2.5">
            {loadingPage && pageItems.length === 0 ? (
              <div className="flex flex-col items-center justify-center py-14 text-center text-[13px] text-muted-foreground">
                {lang === "ko" ? "Cloudflare D1에서 난제 불러오는 중…" : "Querying Cloudflare D1 edge index…"}
              </div>
            ) : pageItems.length === 0 ? (
              <div className="flex flex-col items-center justify-center py-14 text-center">
                <p className="text-[13.5px] text-muted-foreground">{t.noMatches}</p>
                <Button variant="outline" size="sm" onClick={resetAll} className="mt-3">
                  <RotateCcw className="size-3.5" />
                  {t.clearFilters}
                </Button>
              </div>
            ) : (
              <div
                className={cn(
                  "grid gap-2",
                  layoutMode === "grid"
                    ? "grid-cols-1 md:grid-cols-2"
                    : "grid-cols-1"
                )}
              >
                {pageItems.map((p) => {
                  const disc = discMap.get(p.discipline);
                  const isSelected =
                    layoutMode === "split" && activePreview?.id === p.id;
                  return (
                    <article
                      key={p.id}
                      onClick={() => handleCardSelect(p)}
                      onDoubleClick={() => onSelectProblem(p.id)}
                      tabIndex={0}
                      onKeyDown={(e) => {
                        if (e.key === "Enter" || e.key === " ") {
                          e.preventDefault();
                          handleCardSelect(p);
                        }
                      }}
                      className={cn(
                        "group rounded-lg p-3.5 transition-colors outline-none cursor-pointer focus-visible:ring-[3px] focus-visible:ring-ring/50",
                        isSelected
                          ? "glass-chosen"
                          : "bg-card/70 border border-border/60 hover:bg-accent/70"
                      )}
                    >
                      <div className="flex flex-wrap items-center justify-between gap-1.5">
                        <div className="flex flex-wrap items-center gap-1.5">
                          <DisciplinePill
                            discipline={disc}
                            fallbackId={p.discipline}
                            lang={lang}
                          />
                          <TierPill tier={p.verification_tier} lang={lang} />
                          {p.provenance && (
                            <ProvenancePill kind={p.provenance.kind} lang={lang} />
                          )}
                        </div>
                        <StatusPill status={p.status} lang={lang} />
                      </div>

                      <h3 className="mt-2 text-[14.5px] font-semibold leading-snug tracking-tight text-foreground">
                        {displayTitle(p, lang, disc?.ko)}
                      </h3>

                      <p className="mt-1 line-clamp-2 text-[12.5px] leading-relaxed text-muted-foreground">
                        {displayBio(p, lang)}
                      </p>

                      <div className="mt-2.5 flex flex-wrap items-center justify-between gap-2 border-t border-border/50 pt-2 font-mono text-[11px] text-muted-foreground">
                        <div className="flex items-center gap-2.5">
                          <span>
                            {p.source.arxiv
                              ? `arXiv:${p.source.arxiv}`
                              : p.source.doi
                                ? `DOI:${p.source.doi.slice(0, 22)}`
                                : p.source.year}
                          </span>
                          {p.non_vacuity.checked && (
                            <span
                              className="inline-flex items-center gap-1"
                              style={{ color: "var(--tier-l1)" }}
                              title={t.nonVacuityPass}
                            >
                              <CheckCircle2 className="size-3" />
                              <span className="hidden sm:inline">
                                {lang === "ko" ? "비공허" : "non-vac"}
                              </span>
                            </span>
                          )}
                        </div>

                        <div className="flex items-center gap-2.5">
                          {/* Mini reduction pipeline status dots */}
                          <span
                            className="inline-flex items-center gap-0.5"
                            title={`${p.reduction_count} reduction nodes`}
                          >
                            {p.reduction_statuses.map((st, idx) => (
                              <span
                                key={idx}
                                className="size-1.5 rounded-full"
                                style={{
                                  backgroundColor:
                                    st === "verified"
                                      ? "var(--tier-l1)"
                                      : st === "partial"
                                        ? "var(--tier-l3)"
                                        : st === "disproved"
                                          ? "var(--destructive)"
                                          : "var(--border)",
                                }}
                              />
                            ))}
                          </span>
                          <span className="tabular-nums">D{p.difficulty}</span>
                        </div>
                      </div>
                    </article>
                  );
                })}
              </div>
            )}
          </div>

          {totalMatches > PAGE_SIZE && (
            <div className="flex items-center justify-between gap-2 border-t border-border/60 px-3 py-2 text-[11.5px]">
              <span className="font-mono text-muted-foreground tabular-nums">
                {(pageStart + 1).toLocaleString()}–{Math.min(pageStart + PAGE_SIZE, totalMatches).toLocaleString()} /{" "}
                {totalMatches.toLocaleString()}
              </span>
              <div className="flex items-center gap-1.5">
                <Button
                  variant="outline"
                  size="xs"
                  disabled={safePage <= 1 || loadingPage}
                  onClick={() => goToPage(safePage - 1)}
                >
                  <ChevronLeft className="size-3" />
                  <span>{lang === "ko" ? "이전" : "Prev"}</span>
                </Button>
                <span className="min-w-14 text-center font-mono text-foreground/90 tabular-nums">
                  {safePage.toLocaleString()} / {totalPages.toLocaleString()}
                </span>
                <Button
                  variant="outline"
                  size="xs"
                  disabled={safePage >= totalPages || loadingPage}
                  onClick={() => goToPage(safePage + 1)}
                >
                  <span>{lang === "ko" ? "다음" : "Next"}</span>
                  <ChevronRight className="size-3" />
                </Button>
              </div>
            </div>
          )}
        </Panel>

        {/* Right Live Bio-Dossier Preview Pane (Split Bench on xl+) */}
        {layoutMode === "split" && (
          <aside className="bg-card hidden flex-col overflow-hidden rounded-lg xl:sticky xl:top-[4.5rem] xl:flex xl:h-[calc(100vh-5.75rem)]">
            {activePreview ? (
              <>
                <div className="flex items-center justify-between gap-2 border-b border-border/60 px-4 py-2.5">
                  <div className="flex min-w-0 items-center gap-2">
                    <DisciplinePill
                      discipline={discMap.get(activePreview.discipline)}
                      fallbackId={activePreview.discipline}
                      lang={lang}
                    />
                    <span className="truncate font-mono text-[11px] text-muted-foreground">
                      {activePreview.id}
                    </span>
                  </div>
                  <Button
                    variant="default"
                    size="sm"
                    onClick={() => onSelectProblem(activePreview.id)}
                  >
                    <span>{t.openFullDossier}</span>
                    <ArrowRight className="size-3.5" />
                  </Button>
                </div>

                <div className="scrollbar-thin flex-1 space-y-4 overflow-y-auto p-4">
                  <div>
                    <div className="mb-2 flex flex-wrap items-center gap-1.5">
                      <TierPill tier={activePreview.verification_tier} lang={lang} />
                      <StatusPill status={activePreview.status} lang={lang} />
                      {activePreview.provenance && (
                        <ProvenancePill kind={activePreview.provenance.kind} lang={lang} />
                      )}
                      <span className="ml-auto font-mono text-[11px] text-muted-foreground tabular-nums">
                        {t.difficultyLabel} {activePreview.difficulty}/100
                      </span>
                    </div>
                    <h2 className="text-[18px] font-semibold leading-snug tracking-tight text-foreground">
                      {displayTitle(
                        hydratedPreview || activePreview,
                        lang,
                        discMap.get(activePreview.discipline)?.ko
                      )}
                    </h2>
                    <p className="mt-1 text-[12px] text-muted-foreground">
                      {(hydratedPreview?.source.citation || activePreview.source.citation)
                        ? `${hydratedPreview?.source.citation || activePreview.source.citation} · `
                        : `${activePreview.source.authors.join(", ")} (${activePreview.source.year}) · `}
                      <span className="font-mono">{activePreview.source.target_ref}</span>
                    </p>
                  </div>

                  {/* Biological & Clinical Mechanism FIRST */}
                  <section className="glass-panel rounded-lg p-3.5">
                    <div className="mb-1.5 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
                      {t.bioContextTitle}
                    </div>
                    <p className="text-[13px] leading-relaxed text-foreground/90">
                      {displayBio(hydratedPreview || activePreview, lang)}
                    </p>
                  </section>

                  {/* Governing Equations & Open Target */}
                  <section className="glass-panel rounded-lg p-3.5">
                    <div className="mb-1.5 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
                      {t.mathTitle}
                    </div>
                    <p className="text-[12.5px] leading-relaxed text-foreground/85">
                      {hydratedPreview
                        ? hydratedPreview.mathematical_statement
                        : displayOpenQuestion(activePreview, lang)}
                    </p>

                    {hydratedPreview?.equations && hydratedPreview.equations.length > 0 && (
                      <div className="bio-equation-well mt-2.5 space-y-1 overflow-x-auto rounded-md px-3 py-2.5 font-mono text-[12px] text-foreground/95">
                        {hydratedPreview.equations.map((eq, i) => (
                          <div key={i} className="whitespace-pre-wrap">
                            {eq}
                          </div>
                        ))}
                      </div>
                    )}

                    <div className="mt-3 rounded-md border border-border/70 bg-muted/60 px-3 py-2 text-[12.5px]">
                      <span className="font-medium text-foreground">{t.openTargetLabel}: </span>
                      <span className="text-foreground/85">
                        {displayOpenQuestion(hydratedPreview || activePreview, lang)}
                      </span>
                    </div>
                  </section>

                  {/* Non-vacuity biological witness */}
                  <div className="flex items-start gap-2.5 rounded-lg border border-border/70 bg-panel px-3 py-2.5 text-[12px]">
                    <CheckCircle2
                      className="mt-0.5 size-4 shrink-0"
                      style={{ color: "var(--tier-l1)" }}
                    />
                    <div>
                      <div className="font-medium text-foreground">
                        {t.nonVacuityTitle} —{" "}
                        {activePreview.non_vacuity.checked ? t.nonVacuityPass : "Pending"}
                      </div>
                      <p className="mt-0.5 text-muted-foreground">
                        {hydratedPreview?.non_vacuity.witness_summary ||
                          (activePreview.non_vacuity.checked
                            ? lang === "ko"
                              ? "비공허 생물학 파라미터 증인 검증 완료."
                              : "Explicit positive biological parameter witness verified."
                            : lang === "ko"
                              ? "원논문 기반 미해결 난제 (형식증명·수치 검증 시 양수 생물학 파라미터 증인 검증 예정)."
                              : "Primary literature open problem; positive parameter witness pending formal proof or symbolic check.")}
                      </p>
                    </div>
                  </div>

                  {/* Mini reduction tree */}
                  <div>
                    <div className="mb-2 text-[11px] font-medium tracking-wider text-muted-foreground uppercase">
                      {t.reductionTreeTitle} (
                      {hydratedPreview
                        ? hydratedPreview.reduction_tree.length
                        : activePreview.reduction_count}
                      )
                    </div>
                    {hydratedPreview ? (
                      <ReductionTree
                        nodes={hydratedPreview.reduction_tree}
                        lang={lang}
                        compact
                      />
                    ) : (
                      <div className="rounded-lg border border-border/60 bg-panel/60 px-3 py-2.5 text-[12px] text-muted-foreground">
                        {lang === "ko" ? "세부 환원 트리 로딩 중…" : "Loading full reduction tree…"}
                      </div>
                    )}
                  </div>
                </div>

                {/* Dossier footer action strip */}
                <div className="flex items-center justify-between gap-2 border-t border-border/60 px-4 py-3">
                  <div className="flex items-center gap-1.5">
                    <Button
                      variant="outline"
                      size="sm"
                      onClick={() => setCiteProblem(hydratedPreview || activePreview)}
                    >
                      <Quote className="size-3.5" />
                      <span>{t.citeBtn}</span>
                    </Button>
                    <ButtonLink
                      variant="outline"
                      size="sm"
                      href={activePreview.source.url}
                      target="_blank"
                      rel="noreferrer"
                    >
                      <BookOpen className="size-3.5" />
                      <span>{lang === "ko" ? "원 논문" : "Paper"}</span>
                    </ButtonLink>
                  </div>
                  <Button
                    variant="secondary"
                    size="sm"
                    onClick={() => onSelectProblem(activePreview.id)}
                  >
                    <span>
                      {activePreview.has_lean_proof
                        ? lang === "ko"
                          ? "Lean 4 증명 보기"
                          : "Inspect Lean 4"
                        : lang === "ko"
                          ? "상세 보기"
                          : "Full Dossier"}
                    </span>
                    <ArrowRight className="size-3.5" />
                  </Button>
                </div>
              </>
            ) : (
              <div className="flex flex-1 items-center justify-center p-6 text-[13px] text-muted-foreground">
                {t.noMatches}
              </div>
            )}
          </aside>
        )}
      </div>

      {citeProblem && (
        <CitationModal
          problem={citeProblem}
          site={catalog.site}
          lang={lang}
          onClose={() => setCiteProblem(null)}
        />
      )}
    </main>
  );
}

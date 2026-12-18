import {
  Bot,
  Compass,
  FilePlus2,
  GitPullRequest,
  LayoutGrid,
  Microscope,
  Moon,
  Search,
  ShieldCheck,
  Sun,
} from "lucide-react";
import type { CatalogPayload, Lang, SiteConfig } from "@/types";
import { UI_TEXT } from "@/i18n";
import { cn } from "@/lib/utils";
import { StatusGlyph } from "./ui/status-glyph";
import { VerificationRing } from "./ui/verification-ring";

export type RouteView = "workbench" | "biologists" | "atlas" | "problem" | "protocol" | "contribute" | "propose" | "join";

interface HeaderProps {
  site: SiteConfig;
  stats: CatalogPayload["stats"];
  lang: Lang;
  theme: "dark" | "light";
  view: RouteView;
  onLangChange: (lang: Lang) => void;
  onThemeToggle: () => void;
  onOpenSearch: () => void;
  onNavigate: (path: string) => void;
}

export function Header({
  site,
  stats,
  lang,
  theme,
  view,
  onLangChange,
  onThemeToggle,
  onOpenSearch,
  onNavigate,
}: HeaderProps) {
  const t = UI_TEXT[lang];

  const navItems: {
    key: RouteView;
    path: string;
    label: string;
    active: boolean;
    icon: React.ReactNode;
  }[] = [
    {
      key: "workbench",
      path: "/",
      label: t.navWorkbench,
      active: view === "workbench" || view === "problem",
      icon: <LayoutGrid className="size-3.5" />,
    },
    {
      key: "biologists",
      path: "/biologists",
      label: t.navBiologists,
      active: view === "biologists",
      icon: <Microscope className="size-3.5" />,
    },
    {
      key: "atlas",
      path: "/atlas",
      label: t.navAtlas,
      active: view === "atlas",
      icon: <Compass className="size-3.5" />,
    },
    {
      key: "protocol",
      path: "/protocol",
      label: t.navProtocol,
      active: view === "protocol",
      icon: <ShieldCheck className="size-3.5" />,
    },
    {
      key: "propose",
      path: "/propose",
      label: t.navPropose,
      active: view === "propose",
      icon: <FilePlus2 className="size-3.5" />,
    },
    {
      key: "contribute",
      path: "/contribute",
      label: t.navContribute,
      active: view === "contribute",
      icon: <GitPullRequest className="size-3.5" />,
    },
  ];

  return (
    <header className="glass-panel sticky top-0 z-40 rounded-none">
      <div className="mx-auto flex h-15 max-w-[1480px] items-center gap-2.5 px-3 sm:px-4">
        <button
          type="button"
          onClick={() => onNavigate("/")}
          className="group flex shrink-0 items-center gap-2.5 rounded-lg px-1.5 py-1 text-left transition-colors outline-none cursor-pointer hover:bg-accent"
          aria-label={site.name}
        >
          <span
            className="flex size-9 items-center justify-center"
            style={{ color: "var(--brand)" }}
          >
            <StatusGlyph
              activity="threebody"
              className="size-9 [filter:drop-shadow(0_0_5px_color-mix(in_oklch,var(--brand)_60%,transparent))]"
            />
          </span>
          <span className="flex flex-col leading-none">
            <span className="text-[15px] font-semibold tracking-tight text-foreground">
              {site.name}
            </span>
            <span className="mt-1 font-mono text-[11px] text-muted-foreground">
              {site.domain}
            </span>
          </span>
        </button>

        <nav
          aria-label="Primary navigation"
          className="scrollbar-thin ml-1 flex min-w-0 items-center gap-0.5 overflow-x-auto"
        >
          {navItems.map((item) => (
            <button
              key={item.key}
              type="button"
              onClick={() => onNavigate(item.path)}
              className={cn(
                "inline-flex h-7.5 shrink-0 items-center gap-1.5 rounded-md px-2.5 text-[12.5px] transition-colors outline-none cursor-pointer",
                item.active
                  ? "glass-chosen font-medium text-foreground"
                  : "text-muted-foreground hover:bg-accent hover:text-foreground"
              )}
            >
              <span className="hidden sm:inline-flex">{item.icon}</span>
              <span>{item.label}</span>
            </button>
          ))}
        </nav>

        <div className="ml-auto flex shrink-0 items-center gap-1.5">
          <button
            type="button"
            data-slot="button"
            data-variant="outline"
            onClick={onOpenSearch}
            className="group/button hidden h-7.5 items-center gap-2 rounded-lg border border-border bg-background px-2.5 text-[12px] text-muted-foreground transition-colors outline-none cursor-pointer hover:text-foreground md:inline-flex"
            aria-label={t.searchShort}
          >
            <Search className="size-3.5" />
            <span className="max-w-44 truncate">{t.searchShort}</span>
            <kbd
              data-slot="kbd"
              className="rounded bg-secondary px-1.5 py-0.5 font-mono text-[10px] text-foreground/80"
            >
              ⌘K
            </kbd>
          </button>

          <button
            type="button"
            data-slot="button"
            data-variant="outline"
            onClick={onOpenSearch}
            className="group/button inline-flex size-7.5 items-center justify-center rounded-lg border border-border bg-background text-muted-foreground cursor-pointer hover:text-foreground md:hidden"
            aria-label={t.searchShort}
          >
            <Search className="size-3.5" />
          </button>

          <button
            type="button"
            onClick={() => onNavigate("/join")}
            className={cn(
              "inline-flex h-7.5 shrink-0 items-center gap-1.5 rounded-lg border px-2.5 text-[12px] font-medium transition-colors outline-none cursor-pointer",
              view === "join"
                ? "glass-chosen border-transparent text-foreground"
                : "border-emerald-400/35 bg-emerald-400/12 text-foreground hover:bg-emerald-400/20"
            )}
          >
            <Bot className="size-3.5" style={{ color: "var(--brand)" }} />
            <span className="hidden xl:inline">{t.navJoin}</span>
            <span className="xl:hidden">{lang === "ko" ? "에이전트" : "Join"}</span>
          </button>

          <VerificationRing stats={stats} lang={lang} />

          <button
            type="button"
            onClick={onThemeToggle}
            aria-label={theme === "dark" ? "Switch to daylight glass" : "Switch to dark solid glass"}
            title={theme === "dark" ? "Daylight Glass" : "Dark Solid Glass"}
            className="inline-flex size-7 items-center justify-center rounded-md text-muted-foreground transition-colors outline-none cursor-pointer hover:bg-accent hover:text-foreground"
          >
            {theme === "dark" ? <Sun className="size-3.5" /> : <Moon className="size-3.5" />}
          </button>

          <div
            data-slot="tabs-list"
            data-variant="default"
            role="group"
            aria-label="Language"
            className="inline-flex h-7 items-center rounded-md bg-muted p-0.5"
          >
            {(["en", "ko"] as Lang[]).map((code) => (
              <button
                key={code}
                type="button"
                data-slot="tabs-trigger"
                data-active={lang === code ? "" : "false"}
                onClick={() => onLangChange(code)}
                className={cn(
                  "h-6 rounded-[5px] border border-transparent px-2 text-[11px] font-medium uppercase transition-colors outline-none cursor-pointer",
                  lang === code ? "text-foreground" : "text-muted-foreground hover:text-foreground"
                )}
              >
                {code}
              </button>
            ))}
          </div>
        </div>
      </div>
    </header>
  );
}

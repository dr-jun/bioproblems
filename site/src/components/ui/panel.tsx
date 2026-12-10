import * as React from "react";
import { X } from "lucide-react";
import { cn } from "@/lib/utils";
import { Button } from "./button";

/**
 * Adapted from Solid Glass (https://github.com/deeplethe/solid-glass, MIT).
 * The thinnest pane: workspace chrome panels that sit calmly off the ground.
 */
export function Panel({
  title,
  bar,
  actions,
  onClose,
  closeLabel = "Close",
  className,
  children,
  ...props
}: Omit<React.ComponentProps<"section">, "title"> & {
  title: string;
  bar?: React.ReactNode;
  actions?: React.ReactNode;
  onClose?: () => void;
  closeLabel?: string;
}) {
  return (
    <section
      data-slot="panel"
      aria-label={title}
      className={cn("glass-panel flex min-h-0 flex-col overflow-hidden rounded-lg", className)}
      {...props}
    >
      <header
        data-slot="panel-header"
        className={cn(
          "flex h-9 shrink-0 items-center gap-1.5 border-b border-border/60 pr-2",
          bar ? "pl-1.5" : "pl-3"
        )}
      >
        {bar ?? (
          <h2 className="mr-auto truncate text-[12px] font-medium tracking-wide text-foreground/85 uppercase">
            {title}
          </h2>
        )}
        {actions}
        {onClose && (
          <Button
            variant="ghost"
            size="icon-xs"
            aria-label={`${closeLabel} ${title}`}
            onClick={onClose}
          >
            <X className="size-3.5" />
          </Button>
        )}
      </header>
      {children}
    </section>
  );
}

/** A row in a panel's list: lit on hover, wears .glass-chosen when active. */
export function PanelRow({
  chosen,
  className,
  ...props
}: React.ComponentProps<"button"> & { chosen?: boolean }) {
  return (
    <button
      type="button"
      data-slot="panel-row"
      aria-current={chosen || undefined}
      className={cn(
        "flex min-h-7.5 w-full items-center gap-2 rounded-md px-2 py-1 text-left text-[12.5px] text-foreground/85 transition-colors outline-none cursor-pointer hover:bg-accent focus-visible:bg-accent [&_svg]:size-3.5 [&_svg]:shrink-0 [&_svg]:text-muted-foreground",
        chosen && "glass-chosen text-foreground font-medium",
        className
      )}
      {...props}
    />
  );
}

import * as React from "react";
import { X } from "lucide-react";
import { cn } from "@/lib/utils";

/**
 * Adapted from Solid Glass (https://github.com/deeplethe/solid-glass, MIT).
 * A compact pane of clear glass for active filters and attached context.
 */
export function Tag({
  icon,
  onRemove,
  removeLabel = "Remove",
  className,
  children,
  ...props
}: React.ComponentProps<"span"> & {
  icon?: React.ReactNode;
  onRemove?: () => void;
  removeLabel?: string;
}) {
  return (
    <span
      data-slot="tag"
      className={cn(
        "glass-chosen relative inline-flex h-6.5 w-fit max-w-56 items-center gap-1.5 overflow-hidden rounded-md pl-2 text-[11.5px] text-foreground/90 [&_svg]:size-3 [&_svg]:shrink-0",
        onRemove ? "pr-1" : "pr-2",
        className
      )}
      {...props}
    >
      {icon && <span className="relative flex text-muted-foreground">{icon}</span>}
      <span className="relative truncate">{children}</span>
      {onRemove && (
        <button
          type="button"
          aria-label={removeLabel}
          onClick={onRemove}
          className="relative shrink-0 rounded p-0.5 text-muted-foreground outline-none cursor-pointer hover:text-foreground focus-visible:text-foreground [&_svg]:size-3"
        >
          <X />
        </button>
      )}
    </span>
  );
}

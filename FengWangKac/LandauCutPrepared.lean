import FengWangKac.LandauCutInitialData

/-! # A sequence of stopped solutions for the data in Assumption 1.2 -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem initial_decay (hf : InitialDensity a f) (m : ℕ) :
    ∃ K > (0:ℝ), ∀ n, Decay 2 m K (initial n f) := by
  obtain ⟨A,ha,h⟩ := average_decay hf m
  obtain ⟨C,hc,hc'⟩ := cutoff_bound 2
  refine ⟨2^2*(C*A),by positivity,?_⟩
  intro n I hi x
  have hw := weight_pos m x
  rw [mul_assoc,mul_assoc C]
  refine product_bound (bernsteinCutoff_smooth (extent n))
    (SmoothProfile.average_smooth hf.continuous n) hi (by positivity) ?_
  intro J K hj
  exact mul_le_mul (hc' _ (extent_ge n) J (by omega) x)
    (h n K (by omega) x) (abs_nonneg _) hc.le

structure Family (a : InitialBounds) (B T : ℝ) (f : Velocity → ℝ) where
  density : InitialDensity a f
  level : a.L₀ < B
  time : 0 < T
  index : ℕ → ℕ
  mono : StrictMono index
  stop : ℕ → ℝ
  flow : ℕ → ℝ → Velocity → ℝ
  solves : ∀ n, Solution (SmoothProfile.radius (index n)) (extent (index n)) B T
    (initial (index n) f) (flow n) (stop n)

theorem family (hf : InitialDensity a f) (hb : a.L₀ < B) (ht : 0 < T) :
    Nonempty (Family a B T f) := by
  choose τ u hu using fun n => solve (SmoothProfile.radius_pos n) (extent_pos n)
    (initial_start hf hb ht n)
  exact ⟨hf,hb,ht,id,strictMono_id,τ,u,hu⟩

namespace Family

def subsequence (F : Family a B T f) (hφ : StrictMono φ) : Family a B T f where
  density := F.density
  level := F.level
  time := F.time
  index := F.index ∘ φ
  mono := F.mono.comp hφ
  stop := F.stop ∘ φ
  flow := F.flow ∘ φ
  solves n := F.solves (φ n)

end Family

end Cut

end Landau

end FengWangKac

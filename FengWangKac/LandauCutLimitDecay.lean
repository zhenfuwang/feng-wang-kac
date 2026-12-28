import FengWangKac.LandauCutExit

/-! # Positive-time spatial derivatives of the limiting density -/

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

namespace Extraction
open Family
variable (Z : Extraction a B T f)

theorem controlled (ht : t ∈ Ioc 0 Z.τ) :
    Controlled (fun n => Z.family.frozen n t) :=
  Z.family.controlled_of_limit (fun n => Z.family.clock_mem n t)
    ht.1 (Z.clock_limit (Ioc_subset_Icc_self ht))

theorem regular (ht : t ∈ Ioc 0 Z.τ) : ContDiff ℝ ∞ (Z.u t) :=
  (Z.controlled ht).smooth_limit (Z.values t)

theorem word_limit (ht : t ∈ Ioc 0 Z.τ) (I : Word) (x : Velocity) :
    Tendsto (fun n => partialD I (Z.family.frozen n t) x) atTop (𝓝 (partialD I (Z.u t) x)) :=
  (Z.controlled ht).word_limit (Z.values t) I x

theorem second (ht : t ∈ Ioc 0 Z.τ) : Decay 2 4 Z.K (Z.u t) :=
  fun I hi x => le_of_tendsto (Z.word_limit ht I x).abs (Eventually.of_forall fun n =>
    Z.uniform.decay n _ (Z.family.clock_mem n t) I hi x)

theorem decay (hm : 3 ≤ m₀) :
    ∃ K > (0:ℝ), ∀ t ∈ Ioc 0 Z.τ, Decay 2 m₀ K (Z.u t) := by
  obtain ⟨A,hA,ha⟩ := Z.family.decay hm
  refine ⟨A,hA,?_⟩
  intro t ht I hi x
  exact le_of_tendsto (Z.word_limit ht I x).abs
    (ha.mono fun n h => h _ (Z.family.clock_mem n t) I hi x)

theorem smooth_decay (k : ℕ) (hm : 3 ≤ m₀) (hδ : 0 < δ) :
    ∃ K > (0:ℝ), ∀ t ∈ Icc δ Z.τ, Decay k m₀ K (Z.u t) := by
  obtain ⟨K,hK,hk⟩ := Z.family.local_decay k hm (half_pos hδ)
  refine ⟨K,hK,?_⟩
  intro t ht I hi x
  have ht' : t ∈ Ioc 0 Z.τ := ⟨hδ.trans_le ht.1,ht.2⟩
  have h := Z.clock_limit (Ioc_subset_Icc_self ht')
  refine le_of_tendsto (Z.word_limit ht' I x).abs ?_
  filter_upwards [hk (max 1 ‖x‖) (le_max_left _ _),
    h.eventually (le_mem_nhds ((half_lt_self hδ).trans_le ht.1))] with n hn h'
  exact hn _ ⟨h',(Z.family.clock_mem n t).2⟩ I hi x (le_max_right _ _)

end Extraction

end Cut

end Landau

end FengWangKac

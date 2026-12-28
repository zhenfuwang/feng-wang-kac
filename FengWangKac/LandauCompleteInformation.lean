import FengWangKac.LandauCompleteRun

/-! # Two dissipation identities along complete trajectories -/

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

namespace Complete
variable (hu : Complete u) (hi : Admissible a (u 0))
include hu hi

theorem dissipations (ht : 0 < t) :
    Integrable (landauDissipationDensity (u t)) ∧
    HasDerivAt (fun s => velocityEntropy (u s) maxwellian)
      (-landauEntropyDissipation (u t)) t ∧
    (∫ p, fisherPair (u t) p) ≤ 0 ∧
    HasDerivAt (fun s => ∫ v, ‖logGradient (u s) v‖ ^ 2 * u s v)
      ((∫ p, fisherPair (u t) p) / 2) t := by
  obtain ⟨_,_,W,h⟩ := hu.run hi (show 0 < t+1 by positivity)
  have hs : t ∈ Ioo 0 (t+1) := ⟨ht,lt_add_one _⟩
  have he : u =ᶠ[𝓝 t] W.u := mem_of_superset (Icc_mem_nhds ht hs.2) fun _ ha => h ha
  obtain ⟨hd,hd'⟩ := W.entropy_identity hs
  obtain ⟨hf,hf'⟩ := W.fisher_pair hs
  rw [h (Ioo_subset_Icc_self hs)]
  refine ⟨hd,hd'.congr_of_eventuallyEq ?_,hf,hf'.congr_of_eventuallyEq ?_⟩
  · filter_upwards [he] with s h₁ using congrArg (fun g => velocityEntropy g maxwellian) h₁
  · filter_upwards [he] with s h₁
    rw [h₁]

theorem antitone :
    AntitoneOn (fun t => velocityEntropy (u t) maxwellian) (Ici 0) ∧
    AntitoneOn (fun t => ∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) (Ici 0) := by
  constructor <;> intro s hs t ht hst <;> change 0 ≤ t at ht <;>
    obtain ⟨_,_,W,h⟩ := hu.run hi (show 0 < t+1 by positivity) <;>
    have ht' : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩ <;>
    have hs' : s ∈ Icc 0 (t+1) := ⟨hs,hst.trans ht'.2⟩ <;>
    dsimp only <;> rw [h ht',h hs']
  · exact W.entropy_antitone hs' ht' hst
  · exact W.fisher_antitone hs' ht' hst

end Complete

end Landau

end FengWangKac

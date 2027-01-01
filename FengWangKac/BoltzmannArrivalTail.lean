import FengWangKac.BoltzmannLeftPeakCubic
import FengWangKac.BoltzmannSharpTransferTime

/-! # Propagation of cubic tail smallness on shrinking time intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

theorem cubic_tail (hf : Density f) (hi : Integrable (fun v => f v ^ 3))
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, tail (c/r) f ≤ ε*r^2 := by
  obtain ⟨K,hK,hh⟩ := LeftPeak.discard hf hi (show 0 < ε*c^2 by positivity)
  refine ⟨c/K,by positivity,fun r hr => ?_⟩
  have h₀ := hr.1
  have h₁ : K < c/r := (lt_div_iff₀ h₀).mpr ((mul_comm _ _).trans_lt
    ((lt_div_iff₀ hK).mp hr.2))
  have hz := hh.scale (show 0 ≤ r^2/c^2 by positivity)
  refine (integral_mono (excess_int hf (hK.trans h₁).le) hz.integrable ?_).trans
    (hz.le.trans_eq (by field_simp))
  intro v
  change max (f v-c/r) 0 ≤ r^2/c^2 * ({z | K < f z}.indicator (fun z => f z^3) v)
  by_cases hv : c/r < f v
  · rw [indicator_of_mem (show v ∈ {z | K < f z} from h₁.trans hv)]
    have hp := (hK.trans h₁).trans hv
    have hs := pow_le_pow_left₀ hc.le ((div_lt_iff₀ h₀).mp hv).le 2
    refine max_le ((sub_le_self _ (by positivity)).trans ?_) (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs hp.le).trans_eq (by ring)
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hv))]
  exact mul_nonneg (by positivity) (indicator_nonneg (fun z _ => pow_nonneg (hf.nonneg z) _) _)

theorem threshold (hH : 0 < H) (hc : 0 < c) (hA : 0 < A) (hP : 0 < P₂) :
    ∃ x > (0:ℝ), 2*x ≤ c ∧ P₂*x^A*H ≤ 1 := by
  let x := ((P₂*H)⁻¹)^(A⁻¹)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨min x (c/2),by positivity,by linarith [min_le_right x (c/2)],?_⟩
  have he : x^A = (P₂*H)⁻¹ := Real.rpow_inv_rpow (by positivity) hA.ne'
  calc
    _ ≤ P₂*x^A*H := by gcongr; exact min_le_left _ _
    _ = _ := by rw [he]; field_simp

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison

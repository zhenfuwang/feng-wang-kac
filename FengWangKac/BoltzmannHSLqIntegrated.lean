import FengWangKac.BoltzmannHSLqDiss
import FengWangKac.BoltzmannHSLqCanonical

/-! # The integrated Fisher inequality for the physical limiting density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem limit_budget {a b : ℕ → ℝ≥0∞} {k : ℝ≥0∞}
    (h : ∀ n, 2 * a n + b n ≤ k) :
    2 * liminf a atTop + liminf b atTop ≤ k := by
  rw [two_mul,liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat,ENNReal.add_iSup]
  refine iSup_le fun m => ?_
  rw [ENNReal.iSup_add,ENNReal.iSup_add]
  refine iSup_le fun n => ?_
  rw [ENNReal.add_iSup,ENNReal.iSup_add]
  refine iSup_le fun i => ?_
  let N := max (max m n) i
  have hm : m ≤ N := le_max_of_le_left (le_max_left _ _)
  have hn : n ≤ N := le_max_of_le_left (le_max_right _ _)
  have hi : i ≤ N := le_max_right _ _
  refine le_trans ?_ (h N)
  rw [two_mul]
  exact add_le_add (add_le_add (iInf₂_le N hn) (iInf₂_le N hi)) (iInf₂_le N hm)

/-- Twice the Fisher information plus the time integral of the physical
center dissipation never exceeds twice the initial information. -/
theorem Scheme.Limit.integrated {S : Scheme b γ f} (h : S.Limit φ u) (ht : 0 ≤ t) :
    2 * squareIntegral volume (canonical (u t)) +
      (∫⁻ r in Ioc 0 t, center b γ (u r) (canonical (u r))) ≤
        2 * ENNReal.ofReal (Fisher.information f) := by
  have hb : (∫⁻ r in Ioc 0 t, center b γ (u r) (canonical (u r))) ≤
      (∫⁻ r in Ioc 0 t, S.budget φ r) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h.center_lsc hr.1.le (h.canonical_slice hr.1.le)
  have hi := h.information_lsc ht (h.canonical_slice ht)
  have hd := lintegral_liminf_le' (fun n => S.dissipation_meas ht (φ n))
  exact (add_le_add (mul_le_mul_of_nonneg_left hi (bot_le : 0 ≤ (2:ℝ≥0∞))) (hb.trans hd)).trans
    (limit_budget (fun n => S.dissipation_integral ht (φ n)))

end Continuation.Viscosity
end FengWangKac.Boltzmann

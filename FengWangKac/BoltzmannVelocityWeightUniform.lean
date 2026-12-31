import FengWangKac.BoltzmannVelocityWeightLower

/-! # Physical weighted Fisher information and weighted cubic integrability at every time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedLimit

open Fisher Fisher.Weighted Fisher.VelocityWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}

theorem expected_square {G : Velocity → Velocity} (hm : Measurable G) (hB : 0 ≤ B)
    (hh : squareIntegral volume G ≤ ENNReal.ofReal B) :
    Expected volume (fun v => ‖G v‖^2) B := by
  have hn := ae_of_all (volume : Measure Velocity) fun v => sq_nonneg ‖G v‖
  have hi : Integrable (fun v => ‖G v‖^2) :=
    ⟨(hm.norm.pow_const _).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  exact hh

theorem fisher (h : S.Limit φ u) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^4 * ‖canonical (u t) v‖^2) B := by
  obtain ⟨B,hB,hb⟩ := weighted_info S T
  refine ⟨B,hB,fun t ht => ?_⟩
  have hh := (information h ht.1).trans (liminf_le_of_frequently_le
    (Frequently.of_forall fun n => ENNReal.ofReal_le_ofReal (hb (φ n) t ht)))
  have hm : Measurable (quadratic • canonical (u t)) :=
    (show Measurable quadratic by unfold quadratic; fun_prop).smul (h.canonical_slice ht.1).measurable
  have he (v) : ‖(quadratic • canonical (u t)) v‖^2 =
      bracket v^4 * ‖canonical (u t) v‖^2 := by
    change ‖quadratic v • canonical (u t) v‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg (quadratic_pos _).le,mul_pow,← weight_bracket]
    rfl
  simpa only [he] using expected_square hm hB.le hh

theorem cubic_scheme (S : Scheme b γ f) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^12 * S.path n t v^3) B := by
  obtain ⟨B,hB,hb⟩ := weighted_info S T
  obtain ⟨M,hM,hm⟩ := S.moments 2
  refine ⟨1+sobolevFactor^6*(B/2+8*M)^3,by positivity,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht.1
  have he := Weighted.cubic hs
  simp_rw [weight_bracket, ← pow_mul] at he
  refine he.trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  have hi := info_nonneg (S.path n t)
  have hj := Relaxation.moment_nonneg hs.density 2
  have hk := hb n t ht
  have hl := hm n t ht.1
  gcongr

theorem cubic (h : S.Limit φ u) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^12 * u t v^3) B := by
  obtain ⟨B,hB,hb⟩ := cubic_scheme S T
  refine ⟨B,hB,fun t ht => expected_limit (fun n => hb (φ n) t ht) ?_ ?_⟩
  · intro n v
    have := (S.positive (φ n) ht.1).pos v
    positivity
  exact (h.pointwise t ht.1).mono fun _ hx => (hx.pow _).const_mul _

end WeightedLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann

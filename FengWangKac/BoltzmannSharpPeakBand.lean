import FengWangKac.BoltzmannSharpPeakScale

/-! # Velocity-dependent choice of the angular band -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}

/-- Compress the angular band by a polynomial in the center velocity.
Its mass then absorbs the loss of three powers in the coercive term. -/
structure Band (ν R U : ℝ) (j : ℕ) : Prop where
  angular : 0 < ν
  high : 2 ≤ U
  span : Morrey.span R ≤ U
  index : 1 ≤ j
  power : 3 ≤ (j:ℝ)*ν

namespace Band

theorem choose (hn : 0 < ν₀) (hD : 0 < D) (R W : ℝ) :
    ∃ U j, Band ν₀ R U j ∧ W ≤ D*U^ν₀ := by
  obtain ⟨i,hi⟩ := exists_nat_gt (3/ν₀)
  obtain ⟨U,⟨ha,hb⟩,hc⟩ := (((eventually_ge_atTop (2:ℝ)).and
    (eventually_ge_atTop (Morrey.span R))).and
    ((tendsto_rpow_atTop hn).eventually (eventually_ge_atTop (W/D)))).exists
  refine ⟨U,i+1,⟨hn,ha,hb,by omega,?_⟩,(div_le_iff₀' hD).mp hc⟩
  push_cast
  linarith only [(div_lt_iff₀ hn).mp hi,hn]

variable (F : Band ν₀ R U j)
include F

theorem pos : 0 < U := by linarith [F.high]

theorem geometry (hX : 1 ≤ X) (hM : 1 ≤ M) (hk : 0 < k) :
    2*(M^(-k)/(U*X^j)) ≤ π/2 ∧
    Morrey.span R*X*(M^(-k)/(U*X^j)) ≤ M^(-k) := by
  have hx := zero_lt_one.trans_le hX
  have hu := F.pos
  have hm := Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr hk.le)
  have h₁ := one_le_pow₀ (n := j) hX
  have h₂ : X ≤ X^j := by simpa using pow_le_pow_right₀ hX F.index
  constructor
  · rw [← mul_div_assoc]
    refine le_trans ((div_le_iff₀ (by positivity)).mpr
      (show 2*M^(-k) ≤ 1*(U*X^j) by linarith [F.high,le_mul_of_one_le_right hu.le h₁])) ?_
    linarith [Real.two_le_pi]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (M^(-k))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul F.span h₂ hx.le hu.le) (by positivity)

theorem coercive (hX : 1 ≤ X) (hM : 0 < M) :
    U^ν₀*M^(ν₀*k) ≤ (M^(-k)/(U*X^j))^(-ν₀)/X^3 := by
  have hx := zero_lt_one.trans_le hX
  have hu := F.pos
  have ht : X^3 ≤ (X^j)^ν₀ := by
    rw [← Real.rpow_natCast_mul hx.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX (by push_cast; exact F.power)
  rw [le_div_iff₀ (by positivity), Real.div_rpow (by positivity) (by positivity),
    Balance.outer hM, Real.rpow_neg (by positivity),div_inv_eq_mul,
    Real.mul_rpow hu.le (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ U^ν₀*M^(ν₀*k) by positivity)).trans_eq
    (by ring)

end Band

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial

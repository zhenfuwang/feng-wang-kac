import FengWangKac.BoltzmannSoftProjection

/-! # The angular and radial cutoff errors for the logarithmic derivative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

def radialError (a m L B γ ε : ℝ) :=
  2 * (softScale m L * B) * (inverseMass a L * ε^(γ+5))

def softError (a m L γ : ℝ) (b : Angular) (ε : ℝ) :=
  softBound a m L (angleTail b ε) + radialError a m L b.betaTwo γ ε

theorem radialError_nonneg (ha : 0 < a) (hL : 0 ≤ L) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    0 ≤ radialError a m L B γ ε :=
  mul_nonneg (mul_nonneg two_pos.le (mul_nonneg (softScale_nonneg _ _) hB))
    (mul_nonneg (inverseMass_nonneg ha hL) (rpow_nonneg hε _))

theorem softError_nonneg (ha : 0 < a) (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    0 ≤ softError a m L γ b ε :=
  add_nonneg (softBound_nonneg ha hL (angleTail_nonneg _ _))
    (radialError_nonneg ha hL b.second_pos.le hε)

theorem softError_limit (hb : b.Folded) (hl : -3 ≤ γ) (a m L : ℝ) :
    Tendsto (softError a m L γ b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : 0 < γ+5 := by linarith only [hl]
  have hr : Tendsto (fun ε => ε^(γ+5)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (continuous_id.rpow_const (fun _ => Or.inr hp.le)).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := (0:ℝ))
    simpa only [id_eq,Real.zero_rpow hp.ne'] using hh.tendsto
  have he := (((angleTail_limit hb).const_mul (softScale m L)).mul_const (radialConstant a L)).add
    ((hr.const_mul (inverseMass a L)).const_mul (2 * (softScale m L * b.betaTwo)))
  simp only [mul_zero,zero_mul,add_zero] at he
  exact he

theorem RegularSlice.cutoff_error (h : RegularSlice f a m L) (he : GoodCut b ε)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (v : Velocity) :
    |angularProjection (full b γ) f v - projection (cutoff b γ ε) f v| ≤
      softBound a m L (angleTail b ε) * linearEnergy v + radialError a m L b.betaTwo γ ε := by
  have hw := cutoff_frequency he.folded hγ he.range.1 he.range.2
  have hi := h.projection_finite he.folded (W := full b γ) (fun _ => le_rfl) hl hγ v
  have hj := h.projection_finite he.folded (cutoff_le b γ ε) hl hγ v
  have hp := softScale_nonneg m L
  have hd := ((h.radial_bound hl hγ v).scale (mul_nonneg hp (angleTail_nonneg b ε))).add
    ((h.radial_near he.range.1 hl v).scale
      (mul_nonneg two_pos.le (mul_nonneg hp b.second_pos.le)))
  rw [← angularProjection_eq h.density h.continuous (cutoff_axial _ _ _) hw,
    angularProjection_integral h.density,angularProjection_integral h.density,
    ← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hd.integrable ?_).trans (hd.le.trans_eq ?_)
  · filter_upwards with w
    exact (Real.norm_eq_abs _).trans_le (h.pair_error he γ v w)
  rw [softBound,mul_assoc (softScale m L * angleTail b ε)]
  rfl

theorem RegularSlice.cutoff_error_uniform (h : RegularSlice f a m L) (he : GoodCut b ε)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (v : Velocity) :
    |projection (cutoff b γ ε) f v - angularProjection (full b γ) f v| ≤
      softError a m L γ b ε * linearEnergy v := by
  rw [abs_sub_comm,softError,add_mul]
  refine (h.cutoff_error he hl hγ v).trans (add_le_add le_rfl ?_)
  exact le_mul_of_one_le_right
    (radialError_nonneg h.temperature h.bound_pos.le b.second_pos.le he.range.1.le)
    (le_add_of_nonneg_right (sq_nonneg _))

end FengWangKac.Boltzmann

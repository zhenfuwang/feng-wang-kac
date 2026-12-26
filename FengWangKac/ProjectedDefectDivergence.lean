import FengWangKac.ProjectedDefectRepresentation
import FengWangKac.ParallelIntegral
import FengWangKac.ReferenceEvolution

/-!
# Divergence expansion and the 1/N derivative error

Differentiation of the weight and the radial mode produces the two
weighted score observables. Differentiation of the projection
coefficients is controlled by the derivative of a single empirical
sample divided by N. The weight absorbs the velocity factors.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.ProjectedDefect

variable {N : ℕ} {V : Configuration N} {c δ B D R : ℝ} {f : Velocity → ℝ}

private theorem divergence_sum {X Y : Velocity → Velocity} {v : Velocity}
    (hX : DifferentiableAt ℝ X v) (hY : DifferentiableAt ℝ Y v) :
    velocityDivergence (fun w => X w + Y w) v =
      velocityDivergence X v + velocityDivergence Y v := by
  rw [velocityDivergence, velocityDivergence, velocityDivergence, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hx : DifferentiableAt ℝ (fun w => X w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hX
  have hy : DifferentiableAt ℝ (fun w => Y w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hY
  simp only [PiLp.add_apply, gradient, fderiv_fun_add hx hy, map_add]

private def field (A : Velocity → Velocity × ℝ) (v : Velocity) :=
  weight v • (A v).1 + (A v).2 • weight v • v

private theorem divergence_expansion (f : Velocity → ℝ) {A : Velocity → Velocity × ℝ}
    {v : Velocity} (ha : DifferentiableAt ℝ A v) :
    velocityDivergence (field A) v + ⟪field A v, logGradient f v⟫_ℝ =
      ⟪weightScore f v, (A v).1⟫_ℝ + radialWeightScore f v * (A v).2 +
        weight v * (velocityDivergence (fun w => (A w).1) v +
          ⟪gradient (fun w => (A w).2) v, v⟫_ℝ) := by
  have hw := contDiff_weight.differentiable le_rfl v
  have hy : DifferentiableAt ℝ (fun w => weight w • w) v := hw.smul differentiableAt_fun_id
  have h₁ : DifferentiableAt ℝ (fun w => weight w • (A w).1) v := hw.smul ha.fst
  have h₂ : DifferentiableAt ℝ (fun w => (A w).2 • weight w • w) v := ha.snd.smul hy
  unfold field
  rw [divergence_sum h₁ h₂, velocityDivergence_smul hw ha.fst,
    velocityDivergence_smul ha.snd hy, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    weightScore, radialWeightScore, inner_add_left, real_inner_smul_left,
    real_inner_comm (logGradient f v)]
  ring

private theorem coeff_error {A : Velocity → Velocity × ℝ} {v : Velocity}
    (ha : DifferentiableAt ℝ A v) {q : ℝ} (hq : 0 ≤ q)
    (hd : ‖fderiv ℝ A v‖ ≤ q * bracket v) :
    weight v * (velocityDivergence (fun w => (A w).1) v +
      ⟪gradient (fun w => (A w).2) v, v⟫_ℝ) ≤ 4 * q := by
  have h₁ : ‖fderiv ℝ (fun w => (A w).1) v‖ ≤ q * bracket v := by
    rw [ha.hasFDerivAt.fst.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hq (bracket_pos v).le)
    intro x
    exact (le_max_left _ _).trans (((fderiv ℝ A v).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  have h₂ : ‖gradient (fun w => (A w).2) v‖ ≤ q * bracket v := by
    rw [gradient, LinearIsometryEquiv.norm_map, ha.hasFDerivAt.snd.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hq (bracket_pos v).le)
    intro x
    exact (le_max_right _ _).trans (((fderiv ℝ A v).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  have hv := bracket_ge_one v
  have hb := bracket_pos v
  have hl := (le_abs_self _).trans ((velocityDivergence_le ha.fst).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 3)))
  have hr := (real_inner_le_norm (gradient (fun w => (A w).2) v) v).trans
    (mul_le_mul h₂ (norm_le_bracket v) (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add hl hr) (weight_pos v).le).trans ?_
  rw [weight, inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (le_self_pow₀ hv (by decide : 3 ≠ (0 : ℕ))) hq,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by decide : 2 ≤ (3 : ℕ))) hq]

theorem density_bound (hN : 0 < N) (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hV : V ∈ goodConfigurations f δ N) (hj : BoundedField (smallMeanFlux f R) B)
    (hd : CoefficientBound c B D) (i : Fin N) :
    parallelDensity f R i V ≤
      ⟪weightScore f (V i), (coeff c (smallMeanFlux f R) V).1⟫_ℝ +
      radialWeightScore f (V i) * (coeff c (smallMeanFlux f R) V).2 +
      4 * (D * B / N) := by
  let a := coeff (N := N) c (smallMeanFlux f R)
  let A := fun v => a (Function.update V i v)
  have he := coeff_local R hN hc hm hV i
  have hx : A (V i) = a V := by simp [A]
  have hdv : particleDivergence (fun W => parallelFlux f R W i) i V =
      velocityDivergence (field A) (V i) := by
    rw [particleDivergence_congr he]
    simp only [particleDivergence, particleGradient, Function.update_self, velocityDivergence,
      field, A, a]
  have ha : DifferentiableAt ℝ A (V i) := (hd.derivative hj V i).1
  have ht := (hd.derivative hj V i).2
  have hb : 0 ≤ B := by linarith [hj.large]
  have hD := hd.pos
  have herr := coeff_error ha (show 0 ≤ D * B / N by positivity)
    (ht.trans_eq (by ring))
  have hfield : parallelFlux f R V i = field A (V i) := by
    rw [he.eq_of_nhds, field, hx]
  rw [parallelDensity, hdv, hfield, divergence_expansion _ ha, hx]
  exact add_le_add le_rfl herr

private theorem four_squares (u v : Velocity) (a b : ℝ) (x : Velocity × ℝ)
    (hd : 0 < D) (hx : ‖x‖ ≤ D * (‖v‖ + |b|)) :
    ⟪u,x.1⟫_ℝ + a * x.2 ≤ D * (‖u‖ ^ 2 + a ^ 2 + ‖v‖ ^ 2 + b ^ 2) := by
  have hu : ⟪u,x.1⟫_ℝ ≤ ‖u‖ * (D * (‖v‖ + |b|)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans hx) (norm_nonneg _))
  have ha : a * x.2 ≤ |a| * (D * (‖v‖ + |b|)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← Real.norm_eq_abs (x.2)]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (abs_nonneg _)
  refine (add_le_add hu ha).trans ?_
  rw [← add_mul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hd.le
  linarith only [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - |b|), sq_nonneg (|a| - ‖v‖),
    sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- The four squared empirical averages in the proof of Lemma 5.12. -/
def fluctuations (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) :=
  ‖(N : ℝ)⁻¹ • ∑ i, weightScore f (V i)‖ ^ 2 +
    ((∑ i, radialWeightScore f (V i)) / N) ^ 2 +
    ‖(N : ℝ)⁻¹ • ∑ i, smallMeanFlux f R (V i)‖ ^ 2 +
    ((∑ i, ⟪V i, smallMeanFlux f R (V i)⟫_ℝ) / N) ^ 2

theorem average_bound (hN : 0 < N) (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hV : V ∈ goodConfigurations f δ N) (hj : BoundedField (smallMeanFlux f R) B)
    (hd : CoefficientBound c B D) :
    (∑ i, parallelDensity f R i V) / N ≤
      D * fluctuations f R V + 4 * (D * B / N) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hh := four_squares ((N : ℝ)⁻¹ • ∑ i, weightScore f (V i)) _
    ((∑ i, radialWeightScore f (V i)) / N) _ _ hd.pos (hd.coeff_le hj V)
  have hs := sum_le_sum (s := univ) fun i _ => density_bound hN hc hm hV hj hd i
  simp only [sum_add_distrib, ← sum_inner, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_assoc (N : ℝ) 4, mul_div_cancel_left₀ _ hn, add_div, ← div_mul_eq_mul_div, div_eq_inv_mul
    (⟪_, _⟫_ℝ), ← real_inner_smul_left]
  exact add_le_add hh le_rfl

end FengWangKac.ProjectedDefect

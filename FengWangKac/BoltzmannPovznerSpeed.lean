import FengWangKac.BoltzmannPovznerAngular

/-! # The hard-potential factor for ordered and unbalanced pairs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

theorem norm_power (v : Velocity) (γ : ℝ) :
    (‖v‖^2)^(γ/2) = ‖v‖^γ := by
  rw [← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num
  ring_nf

theorem pairDrift_swap (b : Angular) (γ R : ℝ) (p : Pair) :
    pairDrift b γ R p.swap = pairDrift b γ R p := by
  let W := full b γ
  let Q : Orthogonal := LinearIsometryEquiv.neg ℝ
  have he := (turn_preserving Q).integral_comp' (fun σ => W (p.swap,σ) * psiJump R p.swap σ)
  simp only [pairDrift,Jump.generator,Jump.move,Rate.pair_target]
  change (∫ σ, W (p.swap,σ) * psiJump R p.swap σ ∂surface) =
    ∫ σ, W (p,σ) * psiJump R p σ ∂surface
  rw [← he]
  apply integral_congr_ae
  filter_upwards with σ
  apply congrArg₂ (· * ·) (W.exchange_eq (p,σ))
  change psiJump R p.swap (-σ) = _
  simp only [psiJump,outgoing_swap,psiPair,Prod.fst_swap,Prod.snd_swap]
  ring

theorem ordered_norm (he : ‖p.2‖^2 ≤ ‖p.1‖^2) : ‖p.2‖ ≤ ‖p.1‖ :=
  le_of_sq_le_sq he (norm_nonneg _)

theorem ordered_speed (he : ‖p.2‖^2 ≤ ‖p.1‖^2) : speed p ≤ 2 * ‖p.1‖ :=
  (norm_sub_le p.1 p.2).trans (by linarith only [ordered_norm he])

theorem ordered_power (hγ : 0 < γ) (hγ' : γ ≤ 1) (he : ‖p.2‖^2 ≤ ‖p.1‖^2) :
    speed p ^ γ ≤ 2 * (‖p.1‖^2)^(γ/2) := by
  refine (Real.rpow_le_rpow (speed_nonneg _) (ordered_speed he) hγ.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _),norm_power]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hγ')
    (by positivity)

theorem unbalanced_speed (hb : b.Cutoff) (hy : ‖p.2‖^2 ≤ imbalanceCut b * ‖p.1‖^2) :
    (1/2:ℝ) * ‖p.1‖ ≤ speed p := by
  have hh : ‖p.2‖ ≤ (1/2:ℝ) * ‖p.1‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact hy.trans (mul_le_mul_of_nonneg_right
      ((imbalanceCut_bounds hb).2.trans_eq (by norm_num)) (sq_nonneg _))
  unfold speed relative
  linarith only [norm_sub_norm_le p.1 p.2,hh]

theorem unbalanced_power (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hy : ‖p.2‖^2 ≤ imbalanceCut b * ‖p.1‖^2) :
    (1/2:ℝ) * (‖p.1‖^2)^(γ/2) ≤ speed p ^ γ := by
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (unbalanced_speed hb hy) hγ.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg _),norm_power]
  exact mul_le_mul_of_nonneg_right
    (Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hγ') (by positivity)

theorem hard_unbalanced (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hR : 0 < R) (hu : 2*R^2 ≤ energy p) (hy : ‖p.2‖^2 ≤ imbalanceCut b * ‖p.1‖^2) :
    pairDrift b γ R p ≤ -(b.betaTwo/16) * (‖p.1‖^2)^(1+γ/2) := by
  have hx : 0 < ‖p.1‖^2 := by
    have he := hy.trans (mul_le_mul_of_nonneg_right (imbalanceCut_bounds hb).2
      (sq_nonneg ‖p.1‖))
    unfold energy at hu
    nlinarith [sq_pos_of_pos hR]
  have hl := mul_le_mul (unbalanced_power hb hγ hγ' hy)
    (show ‖p.1‖^2 ≤ energy p from le_add_of_nonneg_right (sq_nonneg _))
    hx.le (Real.rpow_nonneg (speed_nonneg p) _)
  rw [pairDrift_eq _ hγ,Real.rpow_add hx,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (drift_unbalanced hb hR hu hy)
    (Real.rpow_nonneg (speed_nonneg p) _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl b.second_pos.le]

theorem hard_ordered_bound (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hR : 0 < R) (he : ‖p.2‖^2 ≤ ‖p.1‖^2) :
    |pairDrift b γ R p| ≤ 4 * b.mass * (‖p.1‖^2 * (‖p.1‖^2)^(γ/2)) := by
  have hu : energy p ≤ 2 * ‖p.1‖^2 := by unfold energy; linarith
  rw [pairDrift_eq _ hγ,abs_mul,abs_of_nonneg (Real.rpow_nonneg (speed_nonneg p) γ)]
  refine (mul_le_mul (ordered_power hγ hγ' he) ((drift_abs hb hR p).trans
    (mul_le_mul_of_nonneg_left hu hb.mass_pos.le)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end FengWangKac.Boltzmann

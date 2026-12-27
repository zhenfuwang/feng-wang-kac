import FengWangKac.BoltzmannPovznerBudget

/-! # A symmetric two-label inequality for the truncated moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

def povznerLoss (b : Angular) := b.betaTwo / 32

theorem loss_pos (b : Angular) : 0 < povznerLoss b :=
  div_pos b.second_pos (by norm_num)

theorem drift_zero (b : Angular) (hγ : 0 < γ) (hR : 0 < R) (he : energy p ≤ R^2) :
    pairDrift b γ R p = 0 := by
  simp [pairDrift_eq b hγ,angularDrift,psiJump_zero hR he]

theorem ordered_drift (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (he : ‖p.2‖^2 ≤ ‖p.1‖^2) :
    pairDrift b γ R p + b.betaTwo / 16 * hardTail γ R (‖p.1‖^2) ≤
      pairCharge b γ R (‖p.1‖^2) (‖p.2‖^2) := by
  have hp : 0 < R := by linarith
  have hx := sq_nonneg ‖p.1‖
  have hy := sq_nonneg ‖p.2‖
  have hc := charge_nonneg hb hp hx hy γ
  have h₁ := (le_abs_self _).trans (hard_ordered_bound hb hγ hγ' hp he)
  rw [hardTail]
  split
  · next hh =>
      have hu : 2*R^2 ≤ energy p := hh.trans (le_add_of_nonneg_right hy)
      rcases le_or_gt (‖p.2‖^2) (imbalanceCut b * ‖p.1‖^2) with hd|hd
      · linarith only [hard_unbalanced hb hγ hγ' hp hu hd,hc]
      have h₂ := comparable_charge hb hγ hγ' hR hh hd
      rw [Real.rpow_add (by nlinarith : 0 < ‖p.1‖^2),Real.rpow_one]
      have ht := mul_le_mul_of_nonneg_right
        (show b.betaTwo/16 ≤ b.mass by linarith [hb.mass_bound,b.second_pos])
        (show 0 ≤ ‖p.1‖^2 * (‖p.1‖^2)^(γ/2) by positivity)
      linarith only [h₁,h₂,ht]
  · next hh =>
      rw [mul_zero,add_zero]
      rcases le_or_gt (‖p.1‖^2) (R^2/2) with hd|hd
      · rw [drift_zero b hγ hp (show energy p ≤ R^2 by unfold energy; linarith)]
        exact hc
      exact h₁.trans (middle_charge hb hγ hγ' hR hd (le_of_not_ge hh) hy)

def pairLoad (b : Angular) (γ R x y : ℝ) :=
  pairCharge b γ R x y + pairCharge b γ R y x

theorem povzner_pair (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (p : Pair) :
    pairDrift b γ R p + povznerLoss b * (hardTail γ R (‖p.1‖^2) + hardTail γ R (‖p.2‖^2)) ≤
      pairLoad b γ R (‖p.1‖^2) (‖p.2‖^2) := by
  have hu (q : Pair) (he : ‖q.2‖^2 ≤ ‖q.1‖^2) :
      pairDrift b γ R q + povznerLoss b * (hardTail γ R (‖q.1‖^2) + hardTail γ R (‖q.2‖^2)) ≤
        pairLoad b γ R (‖q.1‖^2) (‖q.2‖^2) := by
    have hh := mul_le_mul_of_nonneg_left (hardTail_mono hγ R (sq_nonneg _) he) b.second_pos.le
    have hc := charge_nonneg hb (by linarith : 0 < R) (sq_nonneg ‖q.2‖) (sq_nonneg ‖q.1‖) γ
    unfold pairLoad povznerLoss
    linarith only [ordered_drift hb hγ hγ' hR he,hh,hc]
  rcases le_total (‖p.2‖^2) (‖p.1‖^2) with h|h
  · exact hu p h
  simpa only [pairDrift_swap,pairLoad,Prod.fst_swap,Prod.snd_swap,add_comm] using hu p.swap h

end FengWangKac.Boltzmann

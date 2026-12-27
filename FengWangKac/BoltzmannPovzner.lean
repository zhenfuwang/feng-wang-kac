import FengWangKac.BoltzmannPovznerSum

/-! # The pointwise Povzner inequality for the particle generator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}
variable {K D : ℝ} {V : Configuration n} {i j : Fin n}

def pairSum (g : Velocity → ℝ) (p : Pair) := g p.1 + g p.2

theorem step_mean (W : Rate) (hi : i ≠ j) (g : Velocity → ℝ) (V : Configuration n) :
    step W i j (sampleMean g) V =
      (n:ℝ)⁻¹ * W.pair.generator (pairSum g) (extract i j V) := by
  rw [step,Jump.generator,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [sampleMean,sampleSum,sum_collide g hi,decompose_sum g hi,
    Jump.move,Rate.pair_target,after,pairSum]
  change W (extract i j V,σ) * _ = (n:ℝ)⁻¹ * (W (extract i j V,σ) * _)
  simp only [extract]
  ring

theorem master_mean (W : Rate) (g : Velocity → ℝ) (V : Configuration n) :
    master W (sampleMean g) V = normalization n *
      pairs (fun i j => W.pair.generator (pairSum g) (extract i j V)) := by
  rw [master,normalization,mul_comm (n:ℝ)⁻¹,mul_assoc,pairs_mul _ (n:ℝ)⁻¹]
  exact congrArg (((n:ℝ)-1)⁻¹ * ·) (pairs_agree fun i j h => step_mean W h.ne g V)

theorem master_Pmoment (b : Angular) (γ R : ℝ) (V : Configuration n) :
    master (full b γ) (Pmoment R) V = normalization n *
      pairs (fun i j => pairDrift b γ R (extract i j V)) :=
  master_mean _ (fun v => psi R (‖v‖^2)) _

/-- The estimate holds as soon as the velocity threshold is at least one.
A partner-energy weight avoids a separate cardinality argument. -/
theorem povzner (hn : 2 ≤ n) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (he : totalKinetic V ≤ K*n) :
    master (full b γ) (Pmoment R) V ≤
      -povznerLoss b * Tmoment γ R V + povznerFactor b K * R^γ * Bmoment R V := by
  let g := fun v : Velocity => hardTail γ R (‖v‖^2)
  let q := fun i j => pairDrift b γ R (extract i j V)
  have hpair : pairs (fun i j => q i j + povznerLoss b * (g (V i) + g (V j))) ≤
      pairs (fun i j => pairLoad b γ R (‖V i‖^2) (‖V j‖^2)) :=
    pairs_mono fun i j _ => povzner_pair hb hγ hγ' hR (extract i j V)
  rw [pairs_add,← pairs_mul] at hpair
  have h := (mul_le_mul_of_nonneg_left hpair (normalization_pos hn).le).trans
    (pairLoad_bound hn hb hR hK he γ)
  rw [mul_add,mul_left_comm (normalization n) (povznerLoss b),normalized_projection hn g] at h
  rw [master_Pmoment]
  change normalization n * pairs q ≤ -povznerLoss b * sampleMean g V + _
  linarith only [h]

end FengWangKac.Boltzmann

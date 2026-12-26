import FengWangKac.InitialDifferenceLap

/-! # Differential comparison for a centered second difference -/

noncomputable section
open Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.InitialDifference

def coupled (u : Velocity → ℝ) (S b : DiffusionFrame) (x h : Velocity) :=
  frameLaplacian (fun i => S i + b i) u (x+h) +
  frameLaplacian (fun i => S i - b i) u (x-h) - 2 * frameLaplacian S u x

def ComparisonData (u : ℝ → Velocity → ℝ) (D : ℝ) (t : ℝ) (x h : Velocity) :=
  ∃ S b, frameTrace S ≤ D ∧ frameTrace b ≤ D * ‖h‖^2 ∧
    |deriv (fun s => diff (u s) x h) t - coupled (u t) S b x h| ≤ D * ‖h‖^2

def test (u : ℝ → Velocity → ℝ) (A B L e : ℝ) (y : Velocity)
    (t : ℝ) (x h : Velocity) :=
  e * diff (u t) x h - penalty (A + L*t) B y x h

variable {u : ℝ → Velocity → ℝ} {A B L e D t : ℝ} {y x h : Velocity}

theorem test_time (ht : 0 < t)
    (hd : DifferentiableAt ℝ (fun s => diff (u s) x h) t)
    (hm : ∀ s ∈ Icc 0 t, test u A B L e y s x h ≤ test u A B L e y t x h) :
    L * ‖h‖^2 ≤ e * deriv (fun s => diff (u s) x h) t := by
  have hb := ((((hasDerivAt_id' t).const_mul L).const_add A).add_const
    (B * (‖x-y‖^2 + ‖h‖^2))).const_mul (‖h‖^2)
  have hd' := (hd.hasDerivAt.const_mul e).sub hb
  have h₁ := time_nonneg_at_max ht hd'.differentiableAt hm
  rw [hd'.deriv] at h₁
  linarith only [h₁]

theorem test_no_max (hu : ContDiff ℝ (1+1) (u t))
    (hd : DifferentiableAt ℝ (fun s => diff (u s) x h) t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t)
    (hLt : L*t ≤ 1) (he : |e| = 1) (hx : ‖x-y‖ ≤ 1) (hh : ‖h‖ ≤ 1) (hn : h ≠ 0)
    (hc : ComparisonData u D t x h)
    (hbig : D + 6*B*D + (2*(A+1)+18*B)*D < L)
    (hm : ∀ s ∈ Icc 0 t, test u A B L e y s x h ≤ test u A B L e y t x h)
    (hs : ∀ p q : Velocity,
      IsLocalMax (fun r : ℝ => test u A B L e y t (x+r • p) (h+r • q)) 0) : False := by
  obtain ⟨S,b,hS,hb,hr⟩ := hc
  have h₁ := test_time ht hd hm
  have h₂ := lap_bound (A := A+L*t) (e := e) hu hB hx hh hs S b
  have h₃ : e * (deriv (fun s => diff (u s) x h) t - coupled (u t) S b x h) ≤ D * ‖h‖^2 :=
    (le_abs_self _).trans (by rw [abs_mul,he,one_mul]; exact hr)
  have h₄ := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 6 * B * ‖h‖^2)
  have h₅ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(A+1)+18*B)
  have h₆ := mul_le_mul_of_nonneg_right hLt
    (show 0 ≤ frameTrace b from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₇ := mul_lt_mul_of_pos_right hbig (sq_pos_of_pos (norm_pos_iff.mpr hn))
  unfold coupled at h₃
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end FengWangKac.InitialDifference

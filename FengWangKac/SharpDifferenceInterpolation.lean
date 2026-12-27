import FengWangKac.SharpDifferenceOscillation

/-!
# Local interpolation without a maximal operator

At each step subtract a kernel average on the same ball. The next derivative
controls the oscillation, and integration by parts puts all derivatives of
the average on the kernel. Thus only a single local integral is needed.
-/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}

def Top (u : Velocity → ℝ) (v : Velocity) (R E : ℝ) (q : ℕ) : Prop :=
  ∀ (J : Word), J.length = q → ∀ z ∈ closedBall v R, R^q * |partialD J u z| ≤ E

theorem interpolate (m : ℕ) (I : Word) :
    ∃ C > (0:ℝ), ∀ {u b : Velocity → ℝ} {R E : ℝ} {v : Velocity},
      ContDiff ℝ ∞ u → Continuous b → (∀ z, |u z| ≤ b z) → 0 < R → 0 ≤ E →
      Top u v R E (I.length + m) → ∀ z ∈ closedBall v R,
      R^I.length * |partialD I u z| ≤ C * (E + mean R b v) := by
  induction m generalizing I with
  | zero =>
    refine ⟨1,zero_lt_one,fun {u b R E v} _ _ hub _ _ ht z hz => ?_⟩
    rw [one_mul]
    exact (ht I rfl z hz).trans (le_add_of_nonneg_right
      (mean_nonneg (fun z => (abs_nonneg _).trans (hub z)) _ _))
  | succ m ih =>
    choose D _ hd using fun i => ih (i::I)
    obtain ⟨A,hA⟩ := (Set.finite_range D).bddAbove
    obtain ⟨B,hB,hb⟩ := mean_deriv I
    refine ⟨6*|A|+B,by positivity,fun {u b R E v} hu hc hub hR hE ht z hz => ?_⟩
    have hp := mean_nonneg (fun z => (abs_nonneg _).trans (hub z)) R v
    have hk (i : Fin 3) (x : Velocity) (hx : x ∈ closedBall v R) :
        R^(I.length+1) * |partialD (i::I) u x| ≤ |A| * (E + mean R b v) := by
      have he : (i::I).length + m = I.length + (m+1) := by rw [List.length_cons]; omega
      have ht' : Top u v R E ((i::I).length + m) := by rw [he]; exact ht
      exact (hd i hu hc hub hR hE ht' x hx).trans (mul_le_mul_of_nonneg_right
        ((hA (Set.mem_range_self i)).trans (le_abs_self A)) (by positivity))
    refine (descend hu hR (by positivity : 0 ≤ |A| * (E + mean R b v)) I hk hz).trans ?_
    rw [add_mul,mul_assoc]
    exact add_le_add le_rfl ((hb hu hc hub hR v).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE) hB.le))

theorem local_difference (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ {φ : Velocity → Velocity} {R E : ℝ} {v w : Velocity},
      ContDiff ℝ ∞ φ → 0 < R → 0 ≤ E → (∀ i, Top (fun z => φ z i) v R E q) →
      w ∈ closedBall v R →
      ‖φ v - φ w‖ ≤ ‖v-w‖ * (C / R * (E + mean R (fun x => ‖φ x‖) v)) := by
  choose D _ hd using fun i => interpolate (q-1) [i]
  obtain ⟨A,hA⟩ := (Set.finite_range D).bddAbove
  refine ⟨9*(1+|A|),by positivity,fun {φ R E v w} hφ hR hE ht hw => ?_⟩
  let b := fun x => ‖φ x‖
  have hp : 0 ≤ mean R b v := mean_nonneg (fun _ => norm_nonneg _) _ _
  have ha := (by positivity : 0 ≤ (1+|A|) * (E + mean R b v) / R)
  refine (vector_difference hφ ha ?_ hw).trans_eq (by unfold b; ring)
  intro x hx i j
  have he : [j].length + (q-1) = q := by simp only [List.length_singleton]; omega
  have hi : Top (fun z => φ z i) v R E ([j].length + (q-1)) := by rw [he]; exact ht i
  have hb (z) : |φ z i| ≤ b z := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _
  have hu := hd j (component hφ i) hφ.continuous.norm hb hR hE hi x hx
  rw [List.length_singleton,pow_one] at hu
  rw [le_div_iff₀ hR,mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (((hA (Set.mem_range_self j)).trans (le_abs_self A)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity))

end FengWangKac.Sharp.Difference

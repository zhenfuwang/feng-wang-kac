import FengWangKac.SharpCommonJets

/-!
# Uniform increments and Taylor remainders after transport

At fixed particle count the constants can depend on every derivative
of the initial law. Their uniformity in time is what gives regularity
up to the initial slice.
-/

noncomputable section
open MeasureTheory
open scoped NNReal
namespace FengWangKac.Sharp.Common
open HigherBernstein

variable {n : ℕ} {F : Configuration n → ℝ}

def tailMass (n : ℕ) (c : ℝ) := ∫ Y : Configuration (n-1), bell c Y

theorem tailMass_nonneg (n : ℕ) (c : ℝ) : 0 ≤ tailMass n c :=
  integral_nonneg fun _ => (bell_pos _ _).le

theorem RegularInitial.increments (h : RegularInitial F) (hn : 1 ≤ n) :
    ∃ K : ℝ≥0, ∀ t, 0 ≤ t → ∀ X, Response t F X → ∀ w,
      ∀ᵐ v ∂volume, |oneVelocity hn X (v+w) - oneVelocity hn X v| ≤ K * ‖w‖ := by
  have h₀ := h.decay []
  rw [joint_nil] at h₀
  obtain ⟨d,hd,B,hB,hb⟩ := h₀
  obtain ⟨c,hc,A,hA,ha⟩ := uniform_decay (f := fun i => joint [i] F) (fun i => h.decay [i])
  let M := B * tailMass n d
  let L := 3*A * tailMass n c
  have hM : 0 ≤ M := mul_nonneg hB.le (tailMass_nonneg _ _)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (tailMass_nonneg _ _)
  refine ⟨⟨L + 2*M,by positivity⟩,?_⟩
  intro t ht X hx w
  rcases le_total ‖w‖ 1 with hw|hw
  · have hs := (hx.first_shift hn ht w).sub (hx.first hn ht)
    have hh (V : Configuration n) : |(F ∘ shift w) V - F V| ≤ 3*A * ‖w‖ * bell c V := by
      have he : vary F V 0 = F V := congrFun (joint_nil F) V
      have hb' (i : Fin 3) (x : Velocity) (hx : ‖x‖ ≤ 1) :
          |partialD [i] (vary F V) x| ≤ A * bell c V := by
        rw [← joint_shift]
        exact ha i V x hx
      have hi := first_difference ((h.smooth V).differentiable (by simp))
        (mul_nonneg hA.le (bell_pos _ _).le) hb' hw
      rw [he] at hi
      exact hi.trans_eq (by ring)
    filter_upwards [hs.bound_bell hc (by positivity) hh] with v hv
    change _ ≤ (L + 2*M) * ‖w‖
    refine hv.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (show L ≤ L + 2*M by linarith) (norm_nonneg w)))
    unfold L tailMass
    ring
  have hi : ∀ᵐ v ∂volume, |oneVelocity hn X v| ≤ M :=
    (hx.first hn ht).bound_bell hd hB.le hb
  have hj : ∀ᵐ v ∂volume, |oneVelocity hn X (v+w)| ≤ M :=
    (measurePreserving_add_right volume w).quasiMeasurePreserving.ae hi
  filter_upwards [hi,hj] with v hv hv'
  change _ ≤ (L + 2*M) * ‖w‖
  refine (abs_sub _ _).trans ((add_le_add hv' hv).trans ?_)
  exact (show M + M ≤ L + 2*M by linarith).trans (le_mul_of_one_le_right (by positivity) hw)

theorem RegularInitial.remainders (h : RegularInitial F) (hn : 1 ≤ n) :
    ∃ K : ℝ≥0, ∀ t, 0 ≤ t → ∀ X, Response t F X →
      ∀ Y : Fin 3 → Configuration n → ℝ, (∀ i, Response t (joint [i] F) (Y i)) →
      ∀ w, ‖w‖ ≤ 1 → ∀ᵐ v ∂volume,
        |oneVelocity hn X (v+w) - oneVelocity hn X v -
          linear (fun i => oneVelocity hn (Y i) v) w| ≤ K * ‖w‖^2 := by
  obtain ⟨c,hc,A,hA,ha⟩ := uniform_decay
    (f := fun p : Fin 3 × Fin 3 => joint [p.2,p.1] F) (fun p => h.decay _)
  refine ⟨⟨9*A * tailMass n c,mul_nonneg (by positivity) (tailMass_nonneg _ _)⟩,?_⟩
  intro t ht X hx Y hy w hw
  have hu := First.sum Finset.univ (A := fun i V => w i * joint [i] F V)
    (a := fun i v => w i * oneVelocity hn (Y i) v) ht (fun i => ((hy i).first hn ht).scale (w i))
  have hs := ((hx.first_shift hn ht w).sub (hx.first hn ht)).sub hu
  have hh (V : Configuration n) :
      |(F ∘ shift w) V - F V - ∑ i, w i * joint [i] F V| ≤ 9*A * ‖w‖^2 * bell c V := by
    have he : vary F V 0 = F V := congrFun (joint_nil F) V
    have hb (i j : Fin 3) (x : Velocity) (hx : ‖x‖ ≤ 1) :
        |partialD [j,i] (vary F V) x| ≤ A * bell c V := by
      rw [← joint_shift]
      exact ha (i,j) V x hx
    have hi := taylor (h.smooth V) (mul_nonneg hA.le (bell_pos _ _).le) hb hw
    rw [he] at hi
    exact hi.trans_eq (by ring)
  filter_upwards [hs.bound_bell hc (by positivity) hh] with v hv
  rw [linear_apply]
  refine hv.trans_eq ?_
  change _ = 9*A * tailMass n c * ‖w‖^2
  unfold tailMass
  ring

end FengWangKac.Sharp.Common

import FengWangKac.BoltzmannHSLvStep
import FengWangKac.BoltzmannPairForm

/-! # Summing projection inequalities over collision pairs -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A B : Form E} {x y z : E} {h s t M K : ℝ} {C : Set E}
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {S : ι → Form E}

private def Below (a : ℝ) (f : ι → ℝ) : Prop :=
  ∀ b < a, ∀ᶠ i in atTop, b ≤ f i

variable {a b : ℝ} {f g : ι → ℝ}

omit [CompleteSpace E] [Nonempty ι] in
private theorem Below.of_smaller (hm : Form.Increasing S) (hh : Smaller S z y)
    (j : ι) : Below ((S j).energy z) (fun i => (S i).energy y) := by
  intro b hb
  by_cases h : ∀ i, (S i).energy y ≤ b
  · exact False.elim (hb.not_ge (hh b h j))
  push Not at h
  obtain ⟨i,hi⟩ := h
  filter_upwards [eventually_ge_atTop i] with k hk
  exact hi.le.trans (hm hk _)

private theorem Below.mono (ha : Below a f) (h : ∀ i, f i ≤ M) : a ≤ M := by
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨i,hi⟩ := (ha b hb').exists
  exact hb.not_ge (hi.trans (h i))

omit [Nonempty ι] in
private theorem Below.add (ha : Below a f) (hb : Below b g) :
    Below (a+b) (fun i => f i + g i) := by
  intro d hd
  filter_upwards [ha ((d+a-b)/2) (by linarith),hb ((d+b-a)/2) (by linarith)] with i hi hj
  linarith only [hi,hj]

omit [Nonempty ι] in
private theorem Below.mul (ha : Below a f) (hh : 0 ≤ h) :
    Below (h*a) (fun i => h * f i) := by
  rcases hh.eq_or_lt with h0|h0
  · subst h
    simp only [zero_mul]
    exact fun _ hd => Eventually.of_forall fun _ => hd.le
  intro d hd
  filter_upwards [ha (d/h) ((div_lt_iff₀' h0).mpr hd)] with i hi
  exact (div_le_iff₀' h0).mp hi

omit [Nonempty ι] in
private theorem Below.sum {α : Type*} (I : Finset α) {A : α → ℝ} {F : α → ι → ℝ}
    (ha : ∀ j, Below (A j) (F j)) :
    Below (∑ j ∈ I, A j) (fun i => ∑ j ∈ I, F j i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ hd => Eventually.of_forall fun _ => hd.le
  | @insert b I hb ih =>
    simp only [Finset.sum_insert hb]
    exact (ha b).add ih

variable {n : ℕ} {u w : State n} {W : ι → Rate} {L : ι → ℝ}

/-- Any projection decreasing the full energy of each pair separately decreases the
full particle energy. No finite energy assumption on the original state is required. -/
theorem smaller_sum (hn : 2 ≤ n) (hw : ∀ i, (W i).pair.Bounded (L i))
    (hm : ∀ p q : Fin n, p < q → Form.Increasing (fun i => component (hw i) p q))
    (hh : ∀ p q : Fin n, p < q → Smaller (fun i => component (hw i) p q) u w) :
    Smaller (fun i => particleForm hn (hw i)) u w := by
  intro M hb j
  simp only [particle_energy,pairs] at hb ⊢
  refine Below.mono ?_ hb
  apply Below.mul _ (partner_nonneg hn)
  apply Below.sum
  intro p
  apply Below.sum
  intro q
  by_cases hp : p < q
  · simp only [if_pos hp]
    exact Below.of_smaller (hm p q hp) (hh p q hp) j
  simp only [if_neg hp]
  exact fun _ hd => Eventually.of_forall fun _ => hd.le

end ParticleFI
end FengWangKac.Boltzmann

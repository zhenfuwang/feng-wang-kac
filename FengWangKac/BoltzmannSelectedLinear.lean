import FengWangKac.BoltzmannLocalizedLinear
import FengWangKac.BoltzmannExpected
import FengWangKac.SharpGeometrySubsample

/-! # Localized linear concentration on an arbitrary subset of coordinates -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def inclusion (I : Finset (Fin n)) : Fin I.card ↪ Fin n :=
  I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ I))

omit [MeasurableSpace α] in
theorem selected_sum (g : α → ℝ) (x : Fin n → α) (I : Finset (Fin n)) :
    single g (x ∘ inclusion I) = ∑ i ∈ I, g (x i) := by
  have he := Equiv.sum_comp I.equivFin.symm (fun i => g (x i.1))
  exact he.trans (sum_attach I (fun i => g (x i)))

def linearConstant := 2*exp 1 * exp (1/2)

theorem selected_linear (hn : 0 < n) (I : Finset (Fin n)) (hG : MeasurableSet G)
    (hp : 3/4 ≤ (law μ n).real G)
    (hm : Measurable g) (hi : Integrable (fun z => g z ^ 2) μ)
    (hz : (∫ z, g z ∂μ) = 0) (ha : (∫ z, g z ^ 2 ∂μ) ≤ A)
    (hb : ∀ x ∈ G, ∑ i ∈ I, g (x i)^2 ≤ A*n) :
    Expected (law μ n)
      (G.indicator (fun x => exp ((linearScale A / n) * (∑ i ∈ I, g (x i))^2))) linearConstant := by
  let D := {y : Fin I.card → α | single (fun w => g w ^ 2) y ≤ A*n}
  have hD : MeasurableSet D := measurableSet_le (single_meas (hm.pow_const 2)) measurable_const
  have he := Sharp.subsample_law μ (inclusion I)
  have hs : G ⊆ (fun x => x ∘ inclusion I) ⁻¹' D := by
    intro x hx
    change single (fun w => g w ^ 2) (x ∘ inclusion I) ≤ A*n
    rw [selected_sum]
    exact hb x hx
  have hd : 3/4 ≤ (law μ I.card).real D :=
    hp.trans ((measureReal_mono hs).trans_eq (he.measureReal_preimage hD.nullMeasurableSet))
  obtain ⟨hu,hv⟩ := localized_linear hn (show I.card ≤ n by simpa using card_le_univ I)
    hD hd hm hi hz ha (fun _ h => h)
  let f := D.indicator (fun y => exp ((linearScale A / n) * (single g y)^2))
  have hh : Expected (law μ n) (fun x => f (x ∘ inclusion I)) linearConstant :=
    ⟨he.integrable_comp_of_integrable hu,(pull_integral he hu).le.trans hv⟩
  refine hh.mono (Measurable.indicator (by fun_prop) hG)
    (Set.indicator_nonneg (fun _ _ => (exp_pos _).le)) ?_
  intro x
  by_cases hx : x ∈ G
  · unfold f
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∘ inclusion I ∈ D from hs hx),
      selected_sum]
  rw [Set.indicator_of_notMem hx]
  exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _

end FengWangKac.Boltzmann.Sums

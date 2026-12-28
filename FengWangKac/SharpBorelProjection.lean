import FengWangKac.SharpBorelPermutation

/-! # Splitting a product into its first labels and complementary coordinates -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

def first (hk : k ≤ n) (z : Block E n) : Block E k := fun i => z (i.castLE hk)

def project (hk : k ≤ n) (P : Measure (Block E n)) := P.map (first hk)

theorem first_measurable (hk : k ≤ n) : Measurable (first (E := E) hk) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i.castLE hk)

omit [MeasurableSpace E] in
theorem first_append (hk : k ≤ n) (x : Block E k) (y : Block E (n-k)) :
    first hk (append hk x y) = x := by
  funext i
  change Sum.elim x y ((splitIndex hk).symm (splitIndex hk (.inl i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl

theorem append_preserving (μ : Measure E) [IsProbabilityMeasure μ] (hk : k ≤ n) :
    MeasurePreserving (fun z => append hk z.1 z.2)
      ((iid μ k).prod (iid μ (n-k))) (iid μ n) :=
  (measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) (splitIndex hk)
    (MeasurableEquiv.refl E) (fun _ => MeasurePreserving.id μ)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin (n-k) => μ))

instance project_probability (hk : k ≤ n) (P : Measure (Block E n)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (project hk P) :=
  Measure.isProbabilityMeasure_map (first_measurable hk).aemeasurable

end FengWangKac.Sharp.Borel

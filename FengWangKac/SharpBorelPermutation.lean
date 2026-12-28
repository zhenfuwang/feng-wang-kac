import FengWangKac.SharpBorelRadon

/-! # Exchangeability of a law implies symmetry of its likelihood -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

variable {P : Measure (Block E n)} {R : Block E n → ℝ}

def permute (σ : Equiv.Perm (Fin n)) (x : Block E n) : Block E n := x ∘ σ

def Exchangeable (P : Measure (Block E n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), P.map (permute σ) = P

theorem permute_preserving (μ : Measure E) [IsProbabilityMeasure μ] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permute σ) (iid μ n) (iid μ n) :=
  measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ)
    σ.symm (MeasurableEquiv.refl E) (fun _ => MeasurePreserving.id μ)

theorem Exchangeable.symmetric [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hx : Exchangeable P) (hr : Measurable R) (hn : 0 ≤ᵐ[iid μ n] R)
    (he : P = weighted (iid μ n) R) : Symmetric μ R := by
  intro σ
  have hi := (mass hr hn he).1
  have hs := permute_preserving μ σ
  have ht := permute_preserving μ σ.symm
  have hm := hr.comp hs.measurable
  have hp : 0 ≤ᵐ[iid μ n] R ∘ permute σ := hs.quasiMeasurePreserving.ae hn
  have hq := (hs.integrable_comp hr.aestronglyMeasurable).mpr hi
  have hg : MeasurePreserving (permute σ.symm) (weighted (iid μ n) R)
      (weighted (iid μ n) (R ∘ permute σ)) := by
    apply weighted_map hi hn hq hp ht.measurable
    intro g h
    rw [← integral_transport ht (hm.mul h.meas)]
    simp only [Function.comp_apply,permute,Function.comp_assoc,Equiv.symm_comp_self,
      Function.comp_id]
  have hP := hg.map_eq
  rw [← he,hx σ.symm] at hP
  exact (recover hm hp hP).symm.trans (recover hr hn he)

end FengWangKac.Sharp.Borel

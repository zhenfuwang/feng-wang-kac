import FengWangKac.SharpGroupTest

/-!
# Two-sided scalar envelopes and the admissibility of vector kernels
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure Velocity} [IsProbabilityMeasure μ] {n r : ℕ} {B : ℝ}
  {D : Velocity → Velocity → ℝ} {W : Velocity → ℝ} {U : Velocity × Velocity → E}

structure TwoSided (μ : Measure Velocity) (n r : ℕ)
    (D : Velocity → Velocity → ℝ) (B : ℝ) : Prop where
  symm : ∀ v w, D v w = D w v
  envelope : ∀ v, Envelope μ n r (D v) B

theorem TwoSided.integrable (h : TwoSided μ n r D B) (hi : Integrable W μ)
    (hu : Measurable U) (he : ∀ x y, ‖U (x,y)‖^2 ≤ W x * D y x) (y : Velocity) :
    Integrable (fun x => U (x,y)) μ := by
  have hj : Integrable (fun x => D y x * W x) μ := by
    have hd := (h.envelope y).bounded
    obtain ⟨c,hc⟩ := hd.bound
    exact hi.bdd_mul hd.meas.aestronglyMeasurable
      ⟨c,fun x => (Real.norm_eq_abs _).trans_le (hc x)⟩
  have hm : Measurable (fun x : Velocity => (x,y)) := measurable_id.prodMk measurable_const
  refine ((integrable_const (1:ℝ)).add'' hj).mono' (hu.comp hm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  nlinarith [he x y,sq_nonneg (‖U (x,y)‖ - 1)]

theorem TwoSided.averaged (h : TwoSided μ n r D B) (hi : Integrable W μ)
    (hu : Measurable U) (he : ∀ x y, ‖U (x,y)‖^2 ≤ W x * D y x) :
    Admissible μ n r U W (fun z => D z.2 z.1) B := by
  refine Or.inl ⟨?_,he,h.integrable hi hu he⟩
  intro x
  have hs : (fun y => D y x) = D x := funext fun y => h.symm y x
  rw [hs]
  exact h.envelope x

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem TwoSided.fixed (h : TwoSided μ n r D B)
    (he : ∀ x y, ‖U (x,y)‖^2 ≤ W y * D y x) :
    Admissible μ n r U W (fun z => D z.2 z.1) B :=
  Or.inr ⟨h.envelope,he⟩

end FengWangKac.Sharp.DualFlux

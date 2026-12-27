import FengWangKac.SharpBalanceSplit

/-! # Integrated first marginal equation under additive tests -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


theorem sumLabel_action (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    {b : Velocity → ℝ} (hm : Measurable b) (hi : Integrable (fun v => b v * g v)) :
    Integrable (fun V => sumLabel b V * P V) ∧
    (∫ V, sumLabel b V * P V) = N * ∫ v, b v * g v := by
  have ht := First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal hm hi
  simp only [sumLabel,sum_mul]
  refine ⟨integrable_finset_sum _ fun i _ => (ht i).1,?_⟩
  rw [integral_finset_sum _ fun i _ => (ht i).1]
  trans ∑ _i : Fin N, ∫ v, b v * g v
  · exact sum_congr rfl fun i _ => (ht i).2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem weak_identity (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hs : ContDiff ℝ 1 g) (hb : Integrable (fun v => bracket v^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    let Z := centeredTerms μ f φ (shiftScore f A)
    Integrable (fun V => Z V * P V) →
    Measurable (drift μ f φ) → Integrable (fun v => drift μ f φ v * g v) →
    Measurable (column μ f φ) → Integrable (fun v => column μ f φ v * g v) →
    First.weakRate P A (First.psi g f) =
      -scale N * ((∫ V, Z V * P V) / N + localForm μ (g+f) φ +
        (∫ v, drift μ f φ v * g v) + (∫ v, column μ f φ v * g v)) := by
  intro μ φ Z iz md id mc ic
  obtain ⟨ix,ex⟩ := response_action h t hs hb
  obtain ⟨iy,ey⟩ := sumLabel_action h t md id
  obtain ⟨iw,ew⟩ := sumLabel_action h t mc ic
  have he : gradient (First.psi g f) = φ :=
    First.gradient_psi (hs.differentiable le_rfl) h.diff t.pos h.profile.pos
  rw [First.weakRate,First.signedRate]
  simp_rw [decompose h.two μ f he A,mul_assoc (scale N),add_mul]
  rw [integral_const_mul,integral_add ((iz.add'' ix).add'' iy) iw,
    integral_add (iz.add'' ix) iy,integral_add iz ix,ex,ey,ew]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast h.positive.ne'
  field_simp
  rfl

end FengWangKac.Sharp.Balance

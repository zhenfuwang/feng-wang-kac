import FengWangKac.KacFisherPropagationCenter

/-!
# Smooth parameter dependence of one-pair solutions

Finite sums of polynomials in the relative velocity with smooth
parameter-dependent coefficients admit a jointly smooth output.
The parameter may include the center velocity and all other particles.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation Rotation.Solid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive PolynomialFamily : (E → Velocity → ℝ) → Prop
  | tensor {a : E → ℝ} {p : Velocity → ℝ} (ha : ContDiff ℝ ∞ a) (hp : p ∈ coordinateAlgebra) :
      PolynomialFamily (fun y x => a y * p x)
  | add {F G : E → Velocity → ℝ} (hf : PolynomialFamily F) (hg : PolynomialFamily G) :
      PolynomialFamily (fun y x => F y x + G y x)

namespace PolynomialFamily
variable {F G : E → Velocity → ℝ} {s h : ℝ}

theorem parameter {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    PolynomialFamily (fun y _ => a y) := by
  simpa using (tensor ha coordinateAlgebra.one_mem)

theorem relative {p : Velocity → ℝ} (hp : p ∈ coordinateAlgebra) :
    PolynomialFamily (fun (_ : E) x => p x) := by
  simpa using (tensor (contDiff_const (c := (1:ℝ)) : ContDiff ℝ ∞ (fun _ : E => (1:ℝ))) hp)

theorem mul (hf : PolynomialFamily F) (hg : PolynomialFamily G) :
    PolynomialFamily (fun y x => F y x * G y x) := by
  induction hf with
  | @tensor a p ha hp =>
    induction hg with
    | @tensor b q hb hq =>
      have he : (fun y x => a y * p x * (b y * q x)) =
          fun y x => a y * b y * (p x * q x) := by ext; ring
      rw [he]
      exact tensor (ha.mul hb) (coordinateAlgebra.mul_mem hp hq)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂

private theorem even_step {p : Velocity → ℝ}
    (hs : 0 < s) (hh : 0 ≤ h) (hp : p ∈ coordinateAlgebra) :
    ∃ g : Velocity → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, resolvent s h g x = (p x + p (-x)) / 2 := by
  let f := fun x => (p x + p (-x)) / 2
  have he (x) : f (-x) = f x := by simp [f,add_comm]
  have hf : EvenExpansion f := by
    obtain ⟨S,q,hq,hq'⟩ := even_expansion hp
    refine ⟨S,q,hq,fun x => ?_⟩
    rw [he,← hq']
    unfold f
    ring
  obtain ⟨g,hg,he'⟩ := exists_resolvent hs hh hf he
  exact ⟨g,hg,congrFun he'⟩

theorem symmetric_solve (hs : 0 < s) (hh : 0 ≤ h) (hf : PolynomialFamily F) :
    ∃ G : E → Velocity → ℝ, ContDiff ℝ ∞ (Function.uncurry G) ∧
      ∀ y x, resolvent s h (G y) x = (F y x + F y (-x)) / 2 := by
  induction hf with
  | @tensor a p ha hp =>
    obtain ⟨g,hg,he⟩ := even_step hs hh hp
    refine ⟨fun y x => a y * g x,(ha.comp contDiff_fst).mul (hg.comp contDiff_snd),
      fun y x => ?_⟩
    have hx := congrArg (a y * ·) (he x)
    rw [resolvent] at hx
    rw [resolvent,lap_product contDiff_const hg,lap_scalar]
    simp only [pair,X_scalar,zero_mul,Finset.sum_const_zero]
    linarith only [hx]
  | @add A B _ _ h₁ h₂ =>
    obtain ⟨G,hg,hg'⟩ := h₁
    obtain ⟨H,hH,hH'⟩ := h₂
    refine ⟨fun y x => G y x + H y x,hg.add hH,fun y x => ?_⟩
    have ha : ContDiff ℝ ∞ (G y) := hg.comp ((contDiff_const (c := y)).prodMk contDiff_id)
    have hb : ContDiff ℝ ∞ (H y) := hH.comp ((contDiff_const (c := y)).prodMk contDiff_id)
    have h₁' := hg' y x
    have h₂' := hH' y x
    unfold resolvent at *
    rw [lap_plus ha hb]
    linarith only [h₁',h₂']

theorem solve (hs : 0 < s) (hh : 0 ≤ h) (hf : PolynomialFamily F)
    (hp : ∀ y x, 0 < F y x) (he : ∀ y x, F y (-x) = F y x) :
    ∃ G : E → Velocity → ℝ, ContDiff ℝ ∞ (Function.uncurry G) ∧
      (∀ y, resolvent s h (G y) = F y) ∧ (∀ y x, 0 < G y x) ∧ (∀ y x, G y (-x) = G y x) ∧
      ∀ y ρ, Weight ρ → avg ρ (fisher (G y)) ≤ avg ρ (fisher (F y)) := by
  obtain ⟨G,hG,hG'⟩ := symmetric_solve hs hh hf
  have hg (y) : ContDiff ℝ ∞ (G y) := hG.comp ((contDiff_const (c := y)).prodMk contDiff_id)
  have hr (y) : resolvent s h (G y) = F y := by
    funext x
    rw [hG',he]
    ring
  have ha (y) : ∀ x, 0 < resolvent s h (G y) x := by rw [hr]; exact hp y
  have hb (y) : ∀ x, resolvent s h (G y) (-x) = resolvent s h (G y) x := by rw [hr]; exact he y
  refine ⟨G,hG,hr,fun y => resolvent_positive hs hh (hg y) (ha y),
    fun y => resolvent_even hs hh (hg y) (hb y),fun y ρ hw => ?_⟩
  rw [← hr]
  exact fisher_resolvent hw hs hh (hg y) (ha y) (hb y)

end PolynomialFamily

theorem centered_polynomial_step {F : Velocity → Velocity → ℝ} {s h : ℝ}
    (hs : 0 < s) (hh : 0 ≤ h) (hf : PolynomialFamily F)
    (hp : ∀ c x, 0 < F c x) (he : ∀ c x, F c (-x) = F c x) :
    ∃ G : Velocity → Velocity → ℝ, ContDiff ℝ ∞ (Function.uncurry G) ∧
      family s h G = F ∧ (∀ c x, 0 < G c x) ∧ (∀ c x, G c (-x) = G c x) ∧
      ∀ c ρ, Weight ρ →
        avg ρ (externalFisher G c) + avg ρ (fisher (G c)) ≤
          avg ρ (externalFisher F c) + avg ρ (fisher (F c)) := by
  obtain ⟨G,hG,hr,hp',he',_⟩ := hf.solve hs hh hp he
  have heq : family s h G = F := funext hr
  subst F
  exact ⟨G,hG,rfl,hp',he',fun c _ hw => pair_contraction hw hs hh hG hp he c⟩

end FengWangKac.KacFisherPropagation

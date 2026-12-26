import FengWangKac.RotationResolution

/-!
# Angular decomposition of every even polynomial

The coordinate algebra is generated under addition and multiplication.
For the multiplicative step we keep the stronger invariant that an
admissible multiplier preserves the expansion after multiplication by
any homogeneous polynomial.
-/

noncomputable section
open Finset
open scoped ContDiff

namespace FengWangKac.Rotation

open Solid

private theorem extend_modes {s t : Finset ℝ} (hst : s ⊆ t) {q : ℝ → Velocity → ℝ}
    (hq : ∀ a ∈ s, Mode a (q a)) :
    ∃ w : ℝ → Velocity → ℝ, (∀ a, Mode a (w a)) ∧
      ∀ x, (∑ a ∈ s, q a x) = ∑ a ∈ t, w a x := by
  classical
  let w := fun a => if a ∈ s then q a else fun _ => 0
  refine ⟨w,fun a => ?_,fun x => ?_⟩
  · by_cases h : a ∈ s
    · simpa [w,h] using hq a h
    · simpa [w,h] using Mode.zero a
  · refine Eq.trans ?_ (sum_subset hst (f := fun a => w a x)
      (fun a _ ha => by simp [w,ha]))
    exact sum_congr rfl fun a ha => by simp [w,ha]

theorem EvenExpansion.plus {f g : Velocity → ℝ} (hf : EvenExpansion f) (hg : EvenExpansion g) :
    EvenExpansion (fun x => f x + g x) := by
  classical
  obtain ⟨s,p,hp,he⟩ := hf
  obtain ⟨t,q,hq,hf⟩ := hg
  obtain ⟨P,hP,eP⟩ := extend_modes (q := p) (show s ⊆ s ∪ t from subset_union_left)
    (fun a ha => (hp a ha).2)
  obtain ⟨Q,hQ,eQ⟩ := extend_modes (q := q) (show t ⊆ s ∪ t from subset_union_right)
    (fun a ha => (hq a ha).2)
  refine ⟨s ∪ t,fun a x => P a x + Q a x,fun a ha => ⟨?_,(hP a).add (hQ a)⟩,fun x => ?_⟩
  · exact (mem_union.mp ha).elim (fun h => (hp a h).1) (fun h => (hq a h).1)
  · rw [sum_add_distrib,← eP,← eQ,← he,← hf]
    ring

private def Good (f : Velocity → ℝ) :=
  ∀ (n : ℕ) (p : Velocity → ℝ), Hom n p → EvenExpansion (fun x => f x * p x)

theorem even_expansion {p : Velocity → ℝ} (hp : p ∈ coordinateAlgebra) : EvenExpansion p := by
  have h : ∀ f, Good f → Good (fun x => f x * p x) := by
    induction hp using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      intro f hf n q hq
      simp only [mul_assoc]
      exact hf (n+1) _ (.mul i hq)
    | algebraMap c =>
      intro f hf n q hq
      change EvenExpansion (fun x => f x * c * q x)
      simp only [mul_assoc]
      exact hf n _ (hq.scale c)
    | add x y _ _ hx hy =>
      intro f hf n q hq
      simp only [Pi.add_apply,mul_add,add_mul]
      exact (hx f hf n q hq).plus (hy f hf n q hq)
    | mul x y _ _ hx hy =>
      intro f hf
      simp only [Pi.mul_apply,← mul_assoc]
      exact hy _ (hx f hf)
  have h₁ : Good (fun _ => 1) := by
    intro n q hq
    simpa only [one_mul] using hq.expansion
  simpa only [one_mul,mul_one] using h _ h₁ 0 _ (.scalar 1)

end FengWangKac.Rotation

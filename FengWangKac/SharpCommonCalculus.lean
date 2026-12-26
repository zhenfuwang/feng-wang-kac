import FengWangKac.OrderedLogProduct

/-!
# An order calculus for density and logarithmic derivatives

The product rule acts on ordered words, with each split counted with
its multiplicity. The same calculation applies to pointwise Gaussian
envelopes and to every finite moment. The evaluation point may depend
on the parameter, so this also covers common translations at zero.
-/

noncomputable section
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein Ordered

variable {α : Type} {P : ℕ → (α → ℝ) → Prop}

structure Calculus (P : ℕ → (α → ℝ) → Prop) : Prop where
  zero : ∀ j, P j (fun _ => 0)
  add : ∀ {j f g}, P j f → P j g → P j (fun x => f x + g x)
  sub : ∀ {j f g}, P j f → P j g → P j (fun x => f x - g x)
  mul : ∀ {j k f g}, P j f → P k g → P (j+k) (fun x => f x * g x)
  weaken : ∀ {j k f}, j ≤ k → P j f → P k f

def normalized (f : α → Velocity → ℝ) (z : α → Velocity) (I : Word) (x : α) :=
  partialD I (f x) (z x) / f x (z x)

def logarithmic (f : α → Velocity → ℝ) (z : α → Velocity) (I : Word) (x : α) :=
  partialD I (logDensity (f x)) (z x)

def lowerTerms (f : α → Velocity → ℝ) (z : α → Velocity) (i : Fin 3)
    (s : List Split) (x : α) :=
  terms (f x) (partialD [i] (logDensity (f x))) s (z x) / f x (z x)

variable {f : α → Velocity → ℝ} {z : α → Velocity}

theorem lowerTerms_cons (f : α → Velocity → ℝ) (z : α → Velocity) (i : Fin 3)
    (p : Split) (s : List Split) :
    lowerTerms f z i (p :: s) = fun x =>
      normalized f z p.1 x * logarithmic f z (p.2 ++ [i]) x + lowerTerms f z i s x := by
  funext x
  simp only [lowerTerms,terms,List.map_cons,List.sum_cons,Ordered.pair,normalized,
    logarithmic,derivative_append,add_div]
  ring

theorem normalized_eq (hp : ∀ x v, 0 < f x v) (hd : ∀ x, ContDiff ℝ ∞ (f x))
    (z : α → Velocity) (I : Word) (i : Fin 3) :
    normalized f z (I ++ [i]) =
      fun x => logarithmic f z (I ++ [i]) x + lowerTerms f z i (splits I) x := by
  funext x
  have hs : ContDiff ℝ ∞ (logDensity (f x)) := (hd x).log fun v => (hp x v).ne'
  unfold normalized logarithmic lowerTerms
  rw [density_formula (hp x) (jets_of_smooth (I.length+1) hs)
    (jets_of_smooth _ (hd x)) le_rfl,add_div,mul_div_cancel_left₀ _ (hp _ _).ne']

theorem Calculus.lower (h : Calculus P) (b : ℕ) (I : Word) (i : Fin 3)
    (hn : ∀ J : Word, 0 < J.length → J.length ≤ I.length →
      P (J.length-b) (normalized f z J))
    (hl : ∀ J : Word, 0 < J.length → J.length ≤ I.length →
      P (J.length-b) (logarithmic f z J)) :
    P (I.length+1-b) (lowerTerms f z i (splits I)) := by
  suffices ∀ s : List Split, (∀ p ∈ s, p ∈ splits I) →
      P (I.length+1-b) (lowerTerms f z i s) from this _ fun _ hp => hp
  intro s
  induction s with
  | nil =>
    have he : lowerTerms f z i [] = (fun _ => 0) := by funext x; simp [lowerTerms,terms]
    rw [he]
    exact fun _ => h.zero _
  | cons p s ih =>
    intro hs
    obtain ⟨h₁,h₂⟩ := split_lengths (hs p (by simp))
    rw [lowerTerms_cons]
    apply h.add _ (ih fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hx := hn p.1 h₁ (by omega)
    have hy := hl (p.2 ++ [i]) (by simp) (by simp; omega)
    exact h.weaken (by simp; omega) (h.mul hx hy)

theorem Calculus.to_log (h : Calculus P) (b : ℕ)
    (hp : ∀ x v, 0 < f x v) (hd : ∀ x, ContDiff ℝ ∞ (f x))
    (hn : ∀ I : Word, 0 < I.length → P (I.length-b) (normalized f z I)) :
    ∀ I : Word, 0 < I.length → P (I.length-b) (logarithmic f z I) := by
  suffices ∀ m : ℕ, ∀ I : Word, 0 < I.length → I.length ≤ m →
      P (I.length-b) (logarithmic f z I) from fun I hi => this _ _ hi le_rfl
  intro m
  induction m with
  | zero => intro I hi hj; omega
  | succ m ih =>
    intro I hi hj
    induction I using List.reverseRecOn with
    | nil => simp at hi
    | append_singleton I i _ =>
      have hu : I.length ≤ m := by simpa using hj
      have hw := h.lower b I i (fun J hj _ => hn J hj)
        (fun J hj hk => ih J hj (hk.trans hu))
      have he := hn _ hi
      rw [normalized_eq hp hd z I i] at he
      simp only [List.length_append,List.length_singleton] at he ⊢
      simpa only [add_sub_cancel_right] using h.sub he hw

theorem Calculus.to_density (h : Calculus P) (b : ℕ)
    (hp : ∀ x v, 0 < f x v) (hd : ∀ x, ContDiff ℝ ∞ (f x))
    (hl : ∀ I : Word, 0 < I.length → P (I.length-b) (logarithmic f z I)) :
    ∀ I : Word, 0 < I.length → P (I.length-b) (normalized f z I) := by
  suffices ∀ m : ℕ, ∀ I : Word, 0 < I.length → I.length ≤ m →
      P (I.length-b) (normalized f z I) from fun I hi => this _ _ hi le_rfl
  intro m
  induction m with
  | zero => intro I hi hj; omega
  | succ m ih =>
    intro I hi hj
    induction I using List.reverseRecOn with
    | nil => simp at hi
    | append_singleton I i _ =>
      have hu : I.length ≤ m := by simpa using hj
      rw [normalized_eq hp hd z I i]
      apply h.add (hl _ hi)
      simpa only [List.length_append,List.length_singleton] using
        h.lower b I i (fun J hj hk => ih J hj (hk.trans hu)) (fun J hj _ => hl J hj)

end FengWangKac.Sharp.Common

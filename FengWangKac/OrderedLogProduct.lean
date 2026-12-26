import FengWangKac.HigherBernsteinTerms
import FengWangKac.HigherScoreBasis

/-!
# Finite-order product rule and logarithmic derivatives

An ordered word is split with multiplicity. Expanding the derivative
of the density times one derivative of its logarithm leaves a unique
term of highest logarithmic order. The argument only uses derivatives
through the order in question, also at the initial time.
-/

noncomputable section
open Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Ordered
open Higher Bernstein HigherBernstein

variable {m : ℕ} {f g : Velocity → ℝ}

def Jets (m : ℕ) (f : Velocity → ℝ) : Prop :=
  ∀ I : Word, I.length < m → Differentiable ℝ (partialD I f)

theorem Jets.mono {n : ℕ} (h : Jets m f) (hn : n ≤ m) : Jets n f :=
  fun I hi => h I (hi.trans_le hn)

theorem jets_of_smooth (m : ℕ) (hf : ContDiff ℝ ∞ f) : Jets m f :=
  fun I _ => (smooth hf I).differentiable (by simp)

theorem derivative_append (I J : Word) (f : Velocity → ℝ) :
    partialD (I ++ J) f = partialD I (partialD J f) := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [List.cons_append,cons,ih,cons]

theorem Jets.last (h : Jets (m+1) g) (j : Fin 3) : Jets m (partialD [j] g) := by
  intro I hi
  rw [← derivative_append]
  exact h _ (by simp; omega)

def pair (f g : Velocity → ℝ) (p : Split) (v : Velocity) :=
  partialD p.1 f v * partialD p.2 g v

def terms (f g : Velocity → ℝ) (l : List Split) (v : Velocity) :=
  (l.map fun p => pair f g p v).sum

private theorem terms_cons (p : Split) (l : List Split) :
    terms f g (p :: l) = fun v => pair f g p v + terms f g l v := rfl

private theorem terms_diff (hf : Jets m f) (hg : Jets m g) {l : List Split}
    (hl : ∀ p ∈ l, p.1.length + p.2.length < m) : Differentiable ℝ (terms f g l) := by
  induction l with
  | nil => exact differentiable_const 0
  | cons p l ih =>
    have hp := hl p (by simp)
    exact ((hf p.1 (by omega)).mul (hg p.2 (by omega))).add
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

private theorem terms_derivative (hf : Jets m f) (hg : Jets m g) {l : List Split}
    (hl : ∀ p ∈ l, p.1.length + p.2.length < m) (i : Fin 3) (v : Velocity) :
    D (basis i) (terms f g l) v =
      terms f g (l.map (left i)) v + terms f g (l.map (right i)) v := by
  induction l with
  | nil => simp [show terms f g [] = fun _ => 0 from rfl,D]
  | cons p l ih =>
    have hp := hl p (by simp)
    have hq : ∀ q ∈ l, q.1.length + q.2.length < m := fun q hq =>
      hl q (List.mem_cons_of_mem _ hq)
    have hd : Differentiable ℝ (pair f g p) := (hf p.1 (by omega)).mul (hg p.2 (by omega))
    rw [terms_cons,D_add hd (terms_diff hf hg hq),ih hq,List.map_cons,List.map_cons,
      terms_cons,terms_cons]
    unfold pair
    simp only [left,right,cons,D_mul (hf p.1 (by omega)) (hg p.2 (by omega))]
    ring

theorem product (hf : Jets m f) (hg : Jets m g) {I : Word} (hi : I.length ≤ m) :
    partialD I (fun x => f x * g x) =
      fun v => f v * partialD I g v + terms f g (splits I) v := by
  induction I with
  | nil => funext v; simp [splits,terms]
  | cons i I ih =>
    have hI : I.length < m := hi
    have hq : ∀ p ∈ splits I, p.1.length + p.2.length < m := by
      intro p hp
      rw [(split_lengths hp).2]
      exact hI
    have hd : Differentiable ℝ f := hf [] (by simp; omega)
    have hd' : Differentiable ℝ (fun v => f v * partialD I g v) := hd.mul (hg I hI)
    funext x
    rw [cons,ih hI.le,D_add hd' (terms_diff hf hg hq),D_mul hd (hg I hI),
      terms_derivative hf hg hq]
    simp only [terms,splits,List.map_cons,List.sum_cons,pair,cons,nil,List.map_append,List.sum_append]
    ring

theorem density_first (hp : ∀ v, 0 < f v) (hg : Differentiable ℝ (logDensity f))
    (i : Fin 3) :
    partialD [i] f = fun v => f v * partialD [i] (logDensity f) v := by
  have he : (fun x => exp (logDensity f x)) = f :=
    funext fun x => exp_log (hp x)
  have hf : Differentiable ℝ f := by simpa only [he] using hg.exp
  funext v
  change D (basis i) f v = f v * D (basis i) (logDensity f) v
  rw [← gradient_inner,gradient_eq_density_smul_logGradient hf hp,real_inner_smul_left,
    ← gradient_inner]
  rfl

theorem density_formula (hp : ∀ v, 0 < f v) (hg : Jets (m+1) (logDensity f)) (hf : Jets m f)
    {I : Word} (hi : I.length ≤ m) (i : Fin 3) :
    partialD (I ++ [i]) f = fun v => f v * partialD (I ++ [i]) (logDensity f) v +
      terms f (partialD [i] (logDensity f)) (splits I) v := by
  have hd : Differentiable ℝ (logDensity f) := hg [] (by simp)
  rw [derivative_append,density_first hp hd,product hf (hg.last i) hi,derivative_append]

theorem Jets.density (hp : ∀ v, 0 < f v) (hg : Jets m (logDensity f)) : Jets m f := by
  induction m with
  | zero => intro I hi; omega
  | succ m ih =>
    have hf := ih (hg.mono (Nat.le_succ _))
    have hd : Differentiable ℝ (logDensity f) := hg [] (by simp)
    have he : (fun x => exp (logDensity f x)) = f :=
      funext fun x => exp_log (hp x)
    have hd' : Differentiable ℝ f := by simpa only [he] using hd.exp
    intro I hi
    induction I using List.reverseRecOn with
    | nil => exact hd'
    | append_singleton I i _ =>
      simp only [List.length_append,List.length_singleton] at hi
      have hI : I.length < m := by omega
      rw [density_formula hp hg hf hI.le]
      refine (hd'.mul (hg _ (by simpa using hi))).add (terms_diff hf (hg.last i) ?_)
      intro p hp'
      rw [(split_lengths hp').2]
      exact hI

end FengWangKac.Ordered

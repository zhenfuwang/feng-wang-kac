import FengWangKac.KacFisherPropagationReplacement
import FengWangKac.KacFisherPropagationAverage

/-!
# Iterating the implicit pair scheme

Each step takes the average over the exact pair outputs and projects
the result back to positive exchangeable polynomials on a fixed compact
region. The tolerance is independent of the number of time steps.
The initial density may be only C¹.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {D : Set (Configuration N)} {s h ε : ℝ} {F G : Configuration N → ℝ}
  {P : ℕ → Configuration N → ℝ}

structure Replaces (D : Set (Configuration N)) (ε : ℝ) (F G : Configuration N → ℝ) : Prop where
  polynomial : G ∈ configurationAlgebra N
  positive : ∀ V, 0 < G V
  symmetric : Symmetric G
  density : ∀ V ∈ D, |G V - F V| ≤ ε
  fisher : ∀ V ∈ D, |totalCost G V - totalCost F V| ≤ ε

theorem replacement_exists (hD : IsCompact D) (hf : ContDiff ℝ 1 F)
    (hp : ∀ V, 0 < F V) (he : Symmetric F) (hε : 0 < ε) :
    ∃ G, Replaces D ε F G := by
  obtain ⟨G,hp',hn,he',hb⟩ := polynomial_replacement hD hf hp he hε
  exact ⟨G,hp',hn,he',fun V hV => (hb V hV).1,fun V hV => (hb V hV).2⟩

structure Iteration (D : Set (Configuration N)) (s h ε : ℝ)
    (F : Configuration N → ℝ) (P : ℕ → Configuration N → ℝ) : Prop where
  initial : Replaces D ε F (P 0)
  step : ∀ m, ∃ U : Choices N → Configuration N → ℝ, OutputFamily s (N * h / 2) (P m) U ∧
    Replaces D ε (mix U) (P (m+1))

theorem iteration_exists (hN : 0 < N) (hs : 0 < s) (hh : 0 ≤ h) (hε : 0 < ε)
    (hD : IsCompact D) (hf : ContDiff ℝ 1 F) (hp : ∀ V, 0 < F V) (he : Symmetric F) :
    ∃ P, Iteration D s h ε F P := by
  let A := {G : Configuration N → ℝ // G ∈ configurationAlgebra N ∧
    (∀ V, 0 < G V) ∧ Symmetric G}
  obtain ⟨G,hG⟩ := replacement_exists hD hf hp he hε
  let a : A := ⟨G,hG.polynomial,hG.positive,hG.symmetric⟩
  have hnext (x : A) : ∃ y : A, ∃ U : Choices N → Configuration N → ℝ,
      OutputFamily s (N * h / 2) x.val U ∧ Replaces D ε (mix U) y.val := by
    obtain ⟨U,hu,hg,hg',he',_⟩ := symmetric_step hN hs hh x.property.1 x.property.2.1 x.property.2.2
    obtain ⟨B,hB⟩ := replacement_exists hD (hg.of_le (by simp)) hg' he' hε
    exact ⟨⟨B,hB.polynomial,hB.positive,hB.symmetric⟩,U,hu,hB⟩
  choose T ht using hnext
  let p : ℕ → A := Nat.rec a (fun _ y => T y)
  exact ⟨fun m => (p m).val,hG,fun m => ht (p m)⟩

namespace Iteration

theorem state (it : Iteration D s h ε F P) (m : ℕ) :
    P m ∈ configurationAlgebra N ∧ (∀ V, 0 < P m V) ∧ Symmetric (P m) := by
  cases m with
  | zero => exact ⟨it.initial.polynomial,it.initial.positive,it.initial.symmetric⟩
  | succ m =>
    obtain ⟨_,_,hg⟩ := it.step m
    exact ⟨hg.polynomial,hg.positive,hg.symmetric⟩

theorem smooth (it : Iteration D s h ε F P) (m : ℕ) : ContDiff ℝ ∞ (P m) :=
  configuration_smooth (it.state m).1

theorem shell (it : Iteration D s h ε F P) [NeZero N] (hs : 0 < s) (hh : 0 ≤ h)
    (m : ℕ) (E a b : ℝ) (hD : ∀ V, energy V = E → V ∈ D)
    (hb : ∀ V, energy V = E → a ≤ F V ∧ F V ≤ b) :
    ∀ V, energy V = E → a - ((m:ℝ)+1) * ε ≤ P m V ∧ P m V ≤ b + ((m:ℝ)+1) * ε := by
  induction m with
  | zero =>
    intro V hV
    have ht := abs_le.mp (it.initial.density V (hD V hV))
    obtain ⟨hl,hu⟩ := hb V hV
    norm_num
    constructor <;> linarith
  | succ m ih =>
    intro V hV
    obtain ⟨U,hu,hg⟩ := it.step m
    have ht := abs_le.mp (hg.density V (hD V hV))
    have hbound := mix_bounds fun k => hu.shell_bounds hs (by positivity) (it.smooth m) k V
      (fun W hW => ih W (hW.trans hV))
    push_cast
    constructor <;> linarith [hbound.1,hbound.2]

end Iteration
end FengWangKac.KacFisherPropagation

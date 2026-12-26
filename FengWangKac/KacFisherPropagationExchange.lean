import FengWangKac.KacFisherPropagationParticle
import FengWangKac.KacFisherPropagationMixture
import FengWangKac.Exchangeable

/-!
# Symmetric averaging over ordered pairs

An ordered pair is sampled uniformly with replacement. Sampling the
same label twice leaves the density unchanged. Uniqueness on the
slices implies that relabeling the outputs just permutes the summands.
-/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {i j : Fin N} {s h : ℝ} {F G : Configuration N → ℝ}

abbrev Choices (N : ℕ) := Fin N × Fin N

def Symmetric (F : Configuration N → ℝ) :=
  ∀ (σ : Equiv.Perm (Fin N)) V, F (V ∘ σ) = F V

theorem replacePair_relabel (i j : Fin N) (σ : Equiv.Perm (Fin N)) (V : Configuration N)
    (r : Velocity) :
    replacePair i j (V ∘ σ) r = replacePair (σ i) (σ j) V r ∘ σ := by
  funext k
  simp [replacePair,relative_eq,spread,injection_apply]

theorem PairStep.permute (hstep : PairStep i j s h F G) (he : Symmetric F)
    (σ : Equiv.Perm (Fin N)) : PairStep (σ i) (σ j) s h F (G ∘ relabel σ) := by
  intro V
  have ha : slice (σ i) (σ j) (G ∘ relabel σ) V = slice i j G (V ∘ σ) := by
    funext r
    rw [slice,slice,replacePair_relabel,Function.comp_apply,relabel_apply]
  rw [ha,hstep]
  funext r
  rw [slice,slice,replacePair_relabel,he]

theorem self_step (F : Configuration N → ℝ) (s h : ℝ) (i : Fin N) : PairStep i i s h F F := by
  intro V
  have he : slice i i F V = fun _ => F V := by
    funext r
    simp [slice,replacePair,spread]
  funext r
  rw [he,resolvent,Rotation.Solid.lap_scalar,mul_zero,mul_zero,sub_zero]

theorem pairOperator_self (φ : Configuration N → ℝ) (s : ℝ) (i : Fin N) (V : Configuration N) :
    pairOperator i i s φ V = 0 := by simp [pairOperator,relative_eq,rate]

structure OutputFamily (s h : ℝ) (F : Configuration N → ℝ)
    (U : Choices N → Configuration N → ℝ) : Prop where
  smooth : ∀ a, ContDiff ℝ ∞ (U a)
  pos : ∀ a V, 0 < U a V
  step : ∀ a, PairStep a.1 a.2 s h F (U a)

theorem exists_outputs (hs : 0 < s) (hh : 0 ≤ h)
    (hf : F ∈ configurationAlgebra N) (hp : ∀ V, 0 < F V) (he : Symmetric F) :
    ∃ U : Choices N → Configuration N → ℝ, OutputFamily s h F U := by
  have hex (a : Choices N) :
      ∃ G : Configuration N → ℝ, ContDiff ℝ ∞ G ∧ (∀ V, 0 < G V) ∧ PairStep a.1 a.2 s h F G := by
    by_cases ha : a.1 = a.2
    · rw [ha]
      exact ⟨F,configuration_smooth hf,hp,self_step _ _ _ _⟩
    exact exists_pair_step ha hs hh hf hp (he _)
  choose U hu hp' hstep using hex
  exact ⟨U,hu,hp',hstep⟩

namespace OutputFamily

variable {U : Choices N → Configuration N → ℝ}

theorem diagonal (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (i : Fin N) : U (i,i) = F :=
  (hu.step (i,i)).unique hs hh (hu.smooth _) hf (self_step F s h i)

theorem permute (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (he : Symmetric F) (σ : Equiv.Perm (Fin N)) (a : Choices N) :
    U a ∘ relabel σ = U (σ a.1,σ a.2) :=
  ((hu.step a).permute he σ).unique hs hh ((hu.smooth a).comp (relabel_contDiff σ))
    (hu.smooth _) (hu.step _)

theorem symmetric (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (he : Symmetric F) : Symmetric (mix U) := by
  intro σ V
  have eq (a : Choices N) : U a (V ∘ σ) = U (σ a.1,σ a.2) V :=
    congrFun (hu.permute hs hh he σ a) V
  simp only [mix,eq]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.prodCongr σ σ) (fun a => U a V))

theorem shell_bounds (hu : OutputFamily s h F U) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ F) (a : Choices N) (V : Configuration N)
    {l L : ℝ} (hb : ∀ W, energy W = energy V → l ≤ F W ∧ F W ≤ L) :
    l ≤ U a V ∧ U a V ≤ L := by
  obtain ⟨i,j⟩ := a
  by_cases hij : i = j
  · subst j
    rw [hu.diagonal hs hh hf]
    exact hb _ rfl
  exact (hu.step (i,j)).shell_bounds hij hs hh (hu.smooth (i,j)) V hb

end OutputFamily
end FengWangKac.KacFisherPropagation

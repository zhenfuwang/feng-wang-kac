import FengWangKac.KacFisherPropagationCoordinates

/-!
# The one-pair resolvent on the full configuration space

A polynomial in the particle coordinates is a polynomial along every
relative slice with smooth coefficients in the frozen variables.
Uniqueness identifies the outputs obtained from all backgrounds on
a slice. The resulting configuration density is jointly smooth.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {i j : Fin N} {s h : ℝ} {F G : Configuration N → ℝ}

def configurationAlgebra (N : ℕ) :=
  Algebra.adjoin ℝ (Set.range (fun p : Fin N × Fin 3 => fun V : Configuration N => V p.1 p.2))

theorem configuration_smooth (hf : F ∈ configurationAlgebra N) : ContDiff ℝ ∞ F := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a,b⟩,rfl⟩ := hz
    exact (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp (contDiff_apply ℝ Velocity a)
  | algebraMap c => exact contDiff_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

private theorem coordinate_slice (hij : i ≠ j) (k : Fin N) (a : Fin 3) :
    PolynomialFamily (slice i j (fun V => V k a)) := by
  have hc (l : Fin N) : ContDiff ℝ ∞ (fun V : Configuration N => V l a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (contDiff_apply ℝ Velocity l)
  have hp : ContDiff ℝ ∞ (fun V => relative i j V a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (relative i j).contDiff
  have hr : PolynomialFamily (fun (_ : Configuration N) (x : Velocity) => x a) :=
    .relative (Algebra.subset_adjoin (Set.mem_range_self a))
  by_cases hi : k = i
  · subst k
    have he : slice i j (fun V => V i a) =
        fun V r => (V i a - relative i j V a) + r a := by
      funext V r
      simp only [slice,replacePair_left hij,PiLp.add_apply,PiLp.sub_apply]
      ring
    rw [he]
    exact (PolynomialFamily.parameter ((hc i).sub hp)).add hr
  by_cases hj : k = j
  · subst k
    have he : slice i j (fun V => V j a) =
        fun V r => (V j a + relative i j V a) + (-1:ℝ) * r a := by
      funext V r
      simp only [slice,replacePair_right hij,PiLp.sub_apply]
      ring
    rw [he]
    exact (PolynomialFamily.parameter ((hc j).add hp)).add
      ((PolynomialFamily.parameter contDiff_const).mul hr)
  have he : slice i j (fun V => V k a) = fun V _ => V k a := by
    funext V r
    rw [slice,replacePair_other hi hj]
  rw [he]
  exact .parameter (hc k)

theorem polynomial_slice (hij : i ≠ j) (hf : F ∈ configurationAlgebra N) :
    PolynomialFamily (slice i j F) := by
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨k,a⟩,rfl⟩ := hz
    exact coordinate_slice hij k a
  | algebraMap c => exact .parameter contDiff_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

/-- The physical pair generator has a factor of one half in front
of the regularized angular generator. -/
def PairStep (i j : Fin N) (s h : ℝ) (F G : Configuration N → ℝ) : Prop :=
  ∀ V, resolvent s (h / 2) (slice i j G V) = slice i j F V

theorem exists_pair_step (hij : i ≠ j) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : F ∈ configurationAlgebra N) (hp : ∀ V, 0 < F V)
    (he : ∀ V, F (V ∘ Equiv.swap i j) = F V) :
    ∃ G : Configuration N → ℝ, ContDiff ℝ ∞ G ∧ (∀ V, 0 < G V) ∧ PairStep i j s h F G := by
  have hh' : 0 ≤ h / 2 := by positivity
  have hm (V r) : slice i j F V (-r) = slice i j F V r := by
    rw [slice,replacePair_reflect hij,he,slice]
  obtain ⟨U,hU,hstep,hpos,_,_⟩ := (polynomial_slice hij hf).solve hs hh'
    (fun _ _ => hp _) hm
  let G := fun V => U V (relative i j V)
  have hu (V) : ContDiff ℝ ∞ (U V) :=
    hU.comp ((contDiff_const (c := V)).prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ G := hU.comp (contDiff_id.prodMk (relative i j).contDiff)
  refine ⟨G,hg,fun _ => hpos _ _,fun V => ?_⟩
  have heq : slice i j G V = U V := by
    funext r
    have h₁ : U (replacePair i j V r) = U V := by
      refine resolvent_injective hs hh' (hu _) (hu _) fun x => ?_
      rw [hstep,hstep,slice,slice,replacePair_twice hij]
    unfold slice G
    rw [relative_replacePair hij,h₁]
  rw [heq,hstep]

theorem PairStep.unique {H : Configuration N → ℝ} (hs : 0 < s) (hh : 0 ≤ h)
    (hg : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (hu : PairStep i j s h F G)
    (hv : PairStep i j s h F H) : G = H := by
  funext V
  have he := resolvent_injective hs (show 0 ≤ h / 2 by positivity)
    (slice_regular hg i j V) (slice_regular hH i j V)
    (fun x => congrFun ((hu V).trans (hv V).symm) x)
  simpa only [slice,replacePair_self] using congrFun he (relative i j V)

end FengWangKac.KacFisherPropagation

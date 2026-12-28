import FengWangKac.LandauCutBlendTime

/-! # Radius-independent estimates with an elapsed-time weight -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem blend_estimate (hn : 0 < n) (hi : 3 ≤ m₀) (hT : 0 < T)
    (hm : 0 < M) (hK : 0 < K) (hl : 0 < L) (hc : 0 < c) (hC : 0 < C) :
    ∃ d > (0:ℝ), ∃ H > (0:ℝ), ∀ ⦃ε R r B f u τ s⦄, Solution ε R B T f u τ →
      Geometry ε R u τ L c C → 1 ≤ r → 2*r ≤ R → 0 ≤ s →
      (∀ t ∈ Icc s τ, Bounded (u t) K) → (∀ t ∈ Icc s τ, LocalDecay (8*r) n m₀ M (u t)) →
      ∀ t ∈ Icc s τ, ∀ x, blend n r d (t-s) (u t) x ≤ H*weight (m₀+m₀) x := by
  obtain ⟨V,hV,hv⟩ := two_localizers hl
  obtain ⟨U,hU,hu'⟩ := interior_pair hn hi hm hK hc hC
  let D := U+9*V
  have hD : 0 < D := by unfold D; positivity
  let d := balance T D c
  have hd : 0 < d := balance_pos hT hD hc
  have hA : 0 < 3^n*M^2 := by positivity
  have hz := growthCost_pos hT hD hc hA
  obtain ⟨H,hH,hh⟩ := upper_growth (m₀+m₀) T hz hl (mul_pos hd hA)
  refine ⟨d,hd,H,hH,?_⟩
  intro ε R r B f u τ s hu hg hr hR hs hb hp t ht x
  have hr' := zero_lt_one.trans_le hr
  have hsub : Icc s τ ⊆ Icc 0 τ := Icc_subset_Icc hs le_rfl
  have hs' : s ∈ Icc s τ := ⟨le_rfl,ht.1.trans ht.2⟩
  refine hh (u := fun a => blend n r d (a-s) (u a)) (R := 2*r) hs hu.time.2
    (hu.blend_joint hs n r d) (fun a h => blend_smooth (hu.smooth (hsub h)) _ _ _ _)
    (fun _ _ => blend_support hr' _ _ _ _) ?_ ?_ t ht x
  · simpa only [sub_self] using blend_initial hr' hd (hp s hs')
  intro a ha y hy
  have ha' := Ioc_subset_Icc_self ha
  have h := hsub ha'
  have hq := blend_positive hy
  have hy' : ‖y‖ ≤ 2*r := le_of_not_gt fun h' => hq.ne' (cutoff_zero hr' h')
  obtain ⟨S,hS⟩ := frame_exists hu.core (hu.data _ h) y
  have he : Coercive c y S := hg.elliptic _ h y S hS
  have ht' := hg.trace _ h y S hS
  obtain ⟨h₁,h₂⟩ := hu' hu.core hr hR (hu.data _ h) hS he (hg.first _ h) (hb _ ha') (hp _ ha') hy'
  obtain ⟨h₃,h₄⟩ := hv hr ht' hq
  have h₅ : a-s ∈ Icc 0 T := ⟨sub_nonneg.mpr ha.1.le,by linarith [ha.2,hu.time.2]⟩
  exact ⟨_,hu.blend_time hs ha' n r d y,
    blend_growth hT h₅ hc hV hU hA (hu.smooth h) ht' he h₃ h₄
      ((hp a ha').square (by linarith)) h₁ h₂⟩

end Cut

end Landau

end FengWangKac

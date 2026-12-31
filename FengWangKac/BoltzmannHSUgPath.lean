import FengWangKac.BoltzmannHSUgGlobal
import FengWangKac.BoltzmannHSUfSchwartz

/-! # Weighted temporal Taylor bounds in the Schwartz topology -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
open scoped SchwartzMap
variable {P P' : ℝ → 𝓢(Velocity, ℝ)}

def Represents (I : Set ℝ) (P : ℝ → 𝓢(Velocity, ℝ)) (u : ℝ → Velocity → ℝ) :=
  ∀ t ∈ I, ⇑(P t) = u t

theorem Uniform.represent (h : Uniform I u) : ∃ P, Represents I P u := by
  classical
  let F (t : ℝ) (ht : t ∈ I) : 𝓢(Velocity, ℝ) :=
    { toFun := u t
      smooth' := h.smooth ht
      decay' := by
        intro k d
        obtain ⟨M,_,hm⟩ := h.jet k d
        exact ⟨M,jet_seminorm (hm t ht)⟩ }
  refine ⟨fun t => if ht : t ∈ I then F t ht else 0,?_⟩
  intro t ht
  simp only [dif_pos ht]
  rfl

theorem Lipschitz.seminorm (h : Lipschitz I u) (hu : Represents I P u) (k d : ℕ) :
    ∃ M ≥ 0, ∀ s ∈ I, ∀ t ∈ I, SchwartzMap.seminorm ℝ k d (P t-P s) ≤ M * |t-s| := by
  obtain ⟨M,hM,hm⟩ := h.jet k d
  refine ⟨M,hM,fun s hs t ht => seminorm_le ?_⟩
  change Jet k d (⇑(P t) - ⇑(P s)) _
  rw [hu t ht,hu s hs]
  exact hm s hs t ht

theorem Evolves.seminorm (h : Evolves I u u') (hi : Convex ℝ I)
    (g : Lipschitz I u') (hu : Represents I P u) (hv : Represents I P' u') (k d : ℕ) :
    ∃ M ≥ 0, ∀ s ∈ I, ∀ t ∈ I, SchwartzMap.seminorm ℝ k d
      ((t-s)⁻¹ • (P t-P s-(t-s) • P' s)) ≤ M * |t-s| := by
  obtain ⟨M,hM,hm⟩ := h.taylor hi g k (d+1)
  refine ⟨M,hM,fun s hs t ht => seminorm_le ?_⟩
  have hr := ((hm s hs t ht).scale ((t-s)⁻¹)).jet
  have he : |(t-s)⁻¹| * (M*|t-s|^2) = M*|t-s| := by
    rw [abs_inv]
    by_cases hz : |t-s| = 0
    · simp [hz]
    field_simp
  rw [he] at hr
  change Jet k d ((t-s)⁻¹ • (⇑(P t) - ⇑(P s) - (t-s) • ⇑(P' s))) _
  rw [hu t ht,hu s hs,hv s hs]
  exact hr

theorem near_zero {V : ℝ → ℝ} (_hM : 0 ≤ M) (hV : ∀ t ∈ I, V t ≤ M * |t-s|)
    (hε : 0 < ε) : ∀ᶠ t in 𝓝[I] s, V t < ε := by
  have ha : Tendsto (fun t : ℝ => M * |t-s|) (𝓝[I] s) (𝓝 0) := by
    simpa using ((continuous_const.mul (continuous_id.sub continuous_const).abs :
      Continuous (fun t : ℝ => M * |t-s|)).continuousWithinAt (s := I) (x := s)).tendsto
  filter_upwards [ha.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with t ht hI
  exact (hV t hI).trans_lt ht

theorem Lipschitz.continuous (h : Lipschitz I u) (hu : Represents I P u) :
    ContinuousOn P I := by
  intro s hs
  refine ((schwartz_withSeminorms ℝ Velocity ℝ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k,d⟩ ε hε
  obtain ⟨M,hM,hm⟩ := h.seminorm hu k d
  exact near_zero hM (hm s hs) hε

theorem Evolves.derivative (h : Evolves I u u') (hi : Convex ℝ I)
    (g : Lipschitz I u') (hu : Represents I P u) (hv : Represents I P' u') (hs : s ∈ I) :
    HasDerivWithinAt P (P' s) I s := by
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  refine (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul ?_).mpr ?_
  · filter_upwards with t ht
    simp [sub_eq_zero.mp ht]
  refine ((schwartz_withSeminorms ℝ Velocity ℝ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k,d⟩ ε hε
  obtain ⟨M,hM,hm⟩ := h.seminorm hi g hu hv k d
  simpa only [sub_zero] using near_zero hM (hm s hs) hε

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann

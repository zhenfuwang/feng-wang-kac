import FengWangKac.SharpSobolevUniqueness

/-! # Joint construction and sharp local rates with distributional derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

/-- A continuous choice of density is used only at the initial time.
The comparison flow is unique in the local mass and supremum class. -/
structure SobolevFlow (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  reference : Landau.Reference f u
  complete : Landau.Complete u
  unique : ∀ b, IsLandauSolution b →
    ContDiffOn ℝ ∞ (Function.uncurry b) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau b →
    f =ᵐ[volume] b 0 → EqOn u b (Ici 0)

theorem SobolevData.flow (hi : SobolevData L J K f) (hc : Continuous f)
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) : ∃ u, SobolevFlow f u := by
  have ha := Landau.admissible_of_control (hi.control hc hL hJ hK) le_rfl le_rfl
  obtain ⟨u,he,hu⟩ := ha.exists_complete
  have ha' : Landau.Admissible (SobolevData.bounds hL hJ hK) (u 0) := by rwa [he]
  have hi' : SobolevData L J K (u 0) := by rwa [he]
  refine ⟨u,he ▸ hu.reference ha',hu,fun b hb hs hn he' => ?_⟩
  exact hi'.unique hL hJ hK hu.trajectory hb hu.smooth hs hu.norms hn
    ((EventuallyEq.of_eq he).trans he')

theorem local_from_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ {f : Velocity → ℝ}, SobolevData L J K f → Continuous f →
      ∃ u, SobolevFlow f u ∧ ∀ {n : ℕ}, 0 < n →
      (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity f ∧
        UniqueWeakKacFrom F) ∧
      ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity f → LocalRates B T F u := by
  obtain ⟨B,hB,hr⟩ := local_rate_of_sobolev hL hJ hK hT
  refine ⟨B,hB,?_⟩
  intro f hi hc
  obtain ⟨u,hu⟩ := hi.flow hc hL hJ hK
  refine ⟨u,hu,?_⟩
  intro n hn
  have he := hu.reference.initial
  have h := hu.complete
  have hi' : SobolevData L J K (u 0) := by rwa [he]
  have hx := hr u hi' h.nonneg h.joint h.smooth h.norms h.equation hn
  rw [he] at hx
  exact ⟨hi.exists_unique_kac hL hc hn,hx⟩

end FengWangKac.Sharp

import FengWangKac.BoltzmannSeedWeightSelection

/-! # Delayed weighted Fisher bounds uniform in the law, exponent and stopping time -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

/-- The physical law supplies the coercivity constants. Each varying law
dominates it, has the stated angular controls, and satisfies its own
sphere inequality. -/
theorem creation (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ n : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ P > (0:ℝ),
      ∀ ⦃b' : Angular⦄ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b' (budget b) l ν₀ → γ ∈ Icc γ₀ (-2) → (∀ x, full b γ x ≤ full b' γ x) →
      SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      moment (2*(n+6)) (u 0) ≤ N →
      ∀ t ∈ Icc δ T, info j (u t) ≤ P := by
  obtain ⟨k,hk⟩ := selection hb j
  let n := max k (2*(j+1))
  refine ⟨n,fun I hI δ hδ N => ?_⟩
  obtain ⟨M,hM,hm⟩ := moments h₀ n I N
  obtain ⟨c₀,hc,A₀,ha,h⟩ := Seed.uniform h₀ hb.lower_pos ν₀ (budget_pos b) hI (half_pos hδ)
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  obtain ⟨K,hK,hs⟩ := hk hc ha hI hM hd
  obtain ⟨P,hP,_,_,hp⟩ := propagate h₀ (budget_pos b) hK hd j hM
  refine ⟨P,hP,?_⟩
  intro b' γ Λ T c C a A L u hb' hγ hle hg hsq hu hi he hn t ht
  obtain ⟨_,_,_,_,hw,_⟩ := hb'.power
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hM' := hm hw hγ hg hsq hu hi hn
  have hI' (r) (hr : r ∈ Icc (0:ℝ) T) :=
    (Fisher.regular_antitone hu hw hsoft hg hsq (left_mem_Icc.mpr hu.time) hr hr.1).trans hi
  have hs₀ : d ≤ t-d := by unfold d; linarith [ht.1]
  have hst : t-d ∈ Icc 0 T := ⟨hd.le.trans hs₀,(sub_le_self _ hd.le).trans ht.2⟩
  have hd' : d ∈ Icc 0 (T-(t-d)) := ⟨hd.le,by linarith [ht.2]⟩
  have htime (r : ℝ) (hr : r ∈ Icc (0:ℝ) d) : t-d+r ∈ Icc d T :=
    Icc_subset_Icc hs₀ le_rfl (add_time (Icc_subset_Icc_right hd'.2 hr))
  have hv := restrict_solution (shifted_log hu hst) hd'
  have hmv (r) (hr : r ∈ Icc (0:ℝ) d) :=
    hM' _ (Icc_subset_Icc_left hd.le (htime r hr))
  obtain ⟨s,hs',hs₁⟩ := hs hw hsoft hle hg hsq hv le_rfl
    (by simpa [translateTime] using hI' _ hst)
    (fun r hr => h hb' hγ hg hsq hu hi he _ (htime _ hr))
    (fun r hr => hmv r hr k (le_max_left _ _))
  have hv' := shifted_log hv hs'
  have hlast := (hp hb' hγ hg hsq hv' (sub_le_self _ hs'.1)
    (by simpa [translateTime] using hs₁)
    (fun r hr => hmv _ (Icc_subset_Icc_left hs'.1 (add_time hr)) _ (le_max_right _ _))).1
  simpa [translateTime] using hlast _ (right_mem_Icc.mpr hv'.time)

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity

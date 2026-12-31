import FengWangKac.BoltzmannHSEbmOpen

/-! # Interior spatial and temporal Hölder regularity at the angular endpoint -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

theorem joint_continuous {a₀ : ℝ} (ha : a₀ ∈ RegularTimes u X δ) (hδ : 0 < δ)
    (hx : ‖x‖ < X) :
    ContinuousAt (fun p : ℝ × Velocity => value (u p.1) p.2) (a₀,x) := by
  obtain ⟨s,τ,hs,he,M,hM,hp⟩ := ha
  let T : ℝ × Velocity → ℝ := fun p =>
    M * max (‖p.2-x‖^δ) (|p.1-a₀|^(δ/(3+δ)))
  have hd : 0 < δ/(3+δ) := by positivity
  have ht : Continuous T := by
    unfold T
    exact continuous_const.mul (((continuous_snd.sub continuous_const).norm.rpow_const
      (fun _ => Or.inr hδ.le)).max
        ((continuous_fst.sub continuous_const).abs.rpow_const (fun _ => Or.inr hd.le)))
  have hz : T (a₀,x) = 0 := by
    simp [T,Real.zero_rpow hδ.ne',Real.zero_rpow hd.ne']
  have hu := ht.tendsto (a₀,x)
  rw [hz] at hu
  have h₁ : ∀ᶠ p : ℝ × Velocity in 𝓝 (a₀,x), p.1 ∈ Ioo s τ :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds he)
  have h₂ : ∀ᶠ p : ℝ × Velocity in 𝓝 (a₀,x), ‖p.2‖ < X :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hx)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [h₁,h₂] with p ht' hx'
  rw [Real.dist_eq]
  exact hp.holder hδ (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self he) hx'.le hx.le

/-- At the endpoint, the same representative for every velocity radius
is jointly locally Hölder on open intervals covering almost every time.
The open set is allowed to depend on the velocity radius. -/
theorem spacetime (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) :
    let δ := ν₀^2/4000000
    ∃ g : ℝ → Velocity → ℝ, (∀ a ≥ (0:ℝ), g a =ᵐ[volume] u a) ∧
      ∀ X ≥ (0:ℝ), ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ioi 0 ∧
        (∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)), a ∈ U) ∧
        (∀ a ∈ U, ∀ x, ‖x‖ < X → ContinuousAt (Function.uncurry g) (a,x)) ∧
        ∀ a ∈ U, ∃ s τ : ℝ, a ∈ Ioo s τ ∧ ∃ M ≥ (1:ℝ),
          (∀ z ∈ Icc s τ, ∀ x, ‖x‖ ≤ X → g z x ∈ Icc 0 M) ∧
          ∀ z ∈ Icc s τ, ∀ w ∈ Icc s τ, ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X →
            |g z x-g w y| ≤ M * max (‖x-y‖^δ) (|z-w|^(δ/(3+δ))) := by
  intro δ
  have hν := hb.exponent.1
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨fun a => value (u a),fun a ha => value_ae (hl.density a ha),?_⟩
  intro X hX
  refine ⟨RegularTimes u X δ,regular_open _ _ _,regular_pos _ _ _,regular_ae hl hb hu hγ hX,
    fun a ha x hx => joint_continuous ha hd hx,?_⟩
  rintro a ⟨s,τ,_,ha,M,hM,hp⟩
  exact ⟨s,τ,ha,M,hM,hp.1,fun _ hz _ hw _ hx _ hy => hp.holder hd hz hw hx hy⟩

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

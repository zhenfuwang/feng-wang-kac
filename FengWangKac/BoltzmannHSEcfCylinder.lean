import FengWangKac.BoltzmannHSEcfFloor

/-! # A classical time derivative on every compact endpoint patch -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
structure Cylinder (g q : ℝ → Velocity → ℝ) (X ν₀ δ m K t τ : ℝ) : Prop where
  bounds : ∀ a ∈ Ioo t τ, ∀ x, ‖x‖ ≤ X → g a x ∈ Icc m K ∧ |q a x| ≤ K
  time : ∀ a ∈ Ioo t τ, ∀ x, ‖x‖ ≤ X → HasDerivAt (fun z => g z x) (q a x) a
  continuity : ∀ a ∈ Ioo t τ, ∀ c ∈ Ioo t τ, ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X →
    |g a x - g c y| ≤ K * (‖x-y‖^δ + |a-c|) ∧
    |q a x - q c y| ≤ K * max (‖x-y‖^(δ-ν₀)) (|a-c|^temporalOrder (δ-ν₀) ν₀)

theorem cylinder (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hd : δ ∈ Ioc ν₀ (1/2))
    (hp : Parabolic u (X+7) δ C t τ) (hC : 1 ≤ C) :
    ∃ m > (0:ℝ), ∃ K ≥ (1:ℝ),
      Cylinder (fun a => value (u a)) (fun a => value (flux b γ (u a))) X ν₀ δ m K t τ := by
  have h₀ : Parabolic u (X+4) δ C t τ := by
    refine ⟨fun a ha x hx => hp.1 _ ha _ (by linarith),?_⟩
    intro a ha c hc x hx y hy
    exact hp.2 a ha c hc x (by linarith) y (by linarith)
  rw [show X+7 = X+2+5 by ring] at hp
  obtain ⟨M,hM,ho⟩ := flat_flux hl hb hu hγ (by linarith : 0 ≤ X+2) ht hτ hd hp
  obtain ⟨κ,hκ,hF⟩ := floor_on hl X hτ
  let P := pointCost M (δ-ν₀) (fluxPrice b γ f)
  let Q := moduleCost M (δ-ν₀) (fluxPrice b γ f) (Modulus.holderConstant b γ f D ν₀)
  let K := max C (max P Q)
  have h₁ : C ≤ K := le_max_left _ _
  have h₂ : P ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : Q ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hC' := zero_le_one.trans hC
  have hη := sub_pos.mpr hd.1
  have hδ := hb.exponent.1.trans hd.1
  have hq (a) (ha : a ∈ Ioo t τ) (x) (hx : ‖x‖ ≤ X) :
      |value (flux b γ (u a)) x| ≤ K := by
    have ht' := ht.trans ha.1.le
    exact (point_abs (flux_signal hl ht') (hl.flux_l1 ht') (ho a ha) hM hη hx).trans h₂
  have hz (a) (ha : a ∈ Ioo t τ) (x) (hx : ‖x‖ ≤ X) :=
    derivative hl ht hM hC' hδ hη ho h₀ ha hx
  refine ⟨8*κ,by positivity,K,hC.trans h₁,?_,hz,?_⟩
  · intro a ha x hx
    have ht' := ht.trans ha.1.le
    have he := control_of_parabolic h₀ le_rfl hC' (Ioo_subset_Icc_self ha)
    exact ⟨⟨positive_value (hl.density _ ht') (hF _ ⟨ht',ha.2.le⟩) he hC' hδ hx,
      (he.1 x (by linarith)).2.trans h₁⟩,hq a ha x hx⟩
  intro a ha c hc x hx y hy
  refine ⟨density_distance h₀ h₁ (hC'.trans h₁) hz hq ha hc hx hy,?_⟩
  exact (flux_holder hl hb (by linarith) ht hM hη ho ha hc hx hy).trans
    (mul_le_mul_of_nonneg_right h₃ ((Real.rpow_nonneg (norm_nonneg _) _).trans (le_max_left _ _)))

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannHSEasComparison
import FengWangKac.BoltzmannHSLqGlobal

/-! # Endpoint trajectories at backward differentiation times -/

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

theorem floor_on (hl : S.Limit φ u) (X : ℝ) (hT : 0 ≤ T) :
    ∃ κ > (0:ℝ), ∀ a ∈ Icc 0 T, Floor (u a) X κ := by
  obtain ⟨c,hc,A,hA,he⟩ := hl.fisher_solution.floor T hT
  refine ⟨c*exp (-A*(X+2)^2)/8,by positivity,fun t ht => ?_⟩
  filter_upwards [he t ht] with v hv
  intro hu
  refine le_trans ?_ hv
  rw [bell,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (by linarith))) hc.le

structure Setup (u : ℝ → Velocity → ℝ) (ν₀ X t : ℝ) where
  b : Angular
  γ : ℝ
  l : ℝ
  D : ℝ
  β : ℝ → ℝ
  angles : PowerAngles b β ν₀ (π/2) l D
  small : ν₀ < 1/2
  identity : γ = -2-2*ν₀
  high : 1 ≤ X
  time : 0 < t
  initial : Velocity → ℝ
  scheme : Scheme b γ initial
  seq : ℕ → ℕ
  path : scheme.Limit seq u
  G : ℝ
  angular : Charges b ν₀ G
  B : ℝ
  size : 1 ≤ B
  Q : ℝ → ℝ
  positive : ∀ a, 1 ≤ Q a
  integrable : IntegrableOn Q (Ioc 0 t)
  lebesgue : Backward Q t
  regular : ∀ᵐ a ∂volume.restrict (Ioi 0), Regular (u a) ν₀ X B (Q a)
  vanish : Vanishing X (2+ν₀) u t
  κ : ℝ
  reserve : 0 < κ
  lower : ∀ a ∈ Icc 0 t, Floor (u a) X κ

theorem setup_on (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 1 ≤ X) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Nonempty (Setup u ν₀ X t) := by
  obtain ⟨G,hG⟩ := charges hb (by linarith)
  obtain ⟨B,hB,Q,hQ,hi,he⟩ := regular_data hl hb hu hX
  obtain ⟨κ,hκ,hf⟩ := floor_on hl X hT
  filter_upwards [ae_restrict_mem measurableSet_Ioc,backward_ae hT (hi T),
    vanishing_ae hl hb (by linarith) hX hT] with t ht hd hv
  exact ⟨⟨b,γ,l,D,β,hb,hu,hγ,hX,ht.1,f,S,φ,hl,G,hG,B,hB,Q,hQ,hi t,hd,he,hv,
    κ,hκ,fun a ha => hf a ⟨ha.1,ha.2.trans ht.2⟩⟩⟩

theorem setup (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 1 ≤ X) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), Nonempty (Setup u ν₀ X t) := by
  have hh : ∀ᵐ t : ℝ ∂volume, ∀ n : ℕ, t ∈ Ioc 0 (n:ℝ) → Nonempty (Setup u ν₀ X t) :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Ioc).mp
      (setup_on hl hb hu hγ hX (Nat.cast_nonneg n))
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem measurableSet_Ioi] with t ht hv
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact ht n ⟨hv,hn⟩

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

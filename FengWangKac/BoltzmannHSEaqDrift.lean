import FengWangKac.BoltzmannHSEaqOffer

/-! # The endpoint drift inequalities for the tapered mass and two-point increments -/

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

def damping (l ν₀ K κ : ℝ) := κ*K^(-ν₀)*strength l ν₀

def excursion (G ν₀ K κ : ℝ) := κ*K^(-ν₀)*G*2*(blurCost / K^3)

theorem damping_pos (hl : 0 < l) (hK : 1 ≤ K) (hκ : 0 < κ₀) (ν₀ : ℝ) :
    0 < damping l ν₀ K κ₀ := mul_pos (by positivity) (strength_pos hl _)

theorem excursion_pos (hG : 1 ≤ G) (hK : 1 ≤ K) (hκ : 0 < κ₀) (ν₀ : ℝ) :
    0 < excursion G ν₀ K κ₀ := by
  have hB := blurCost_pos
  unfold excursion
  positivity

theorem tapered_nn (hf : Density f) (hr : 0 < r) (X : ℝ) (x : Velocity) :
    0 ≤ tapered X (cone r) f x :=
  mul_nonneg (gate_nn _ _) (sample_nn hf hr _)

theorem test_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P) (hp : Probe r ψ)
    (hc : Cap f X r B Z) (hs : Separation K A L r) (hκ : 0 < κ₀) (hF : Floor f X κ₀)
    (hx : Top X ψ f x) (hη : 0 < η) (hW : 0 ≤ W) (hw : Offer X K r W ψ f x)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X ψ f x + damping l ν₀ K κ₀ * tapered X ψ f x ≤
      price γ ν₀ X B G L A η r P f * Z + source G B * r^(3+ν₀)*P +
        κ₀*K^(-ν₀)*G*W := by
  have h₁ := contact_reserve hg hγ hf hp hc hs hκ.le hF hx hη hi
  have h₂ := mul_le_mul_of_nonneg_left (reserve_damping hb hg hf.basic hp hx hs hW hw) hκ.le
  unfold damping
  linarith only [h₁,h₂]

theorem cone_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P) (hc : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 < κ₀) (hF : Floor f X κ₀)
    (hx : Top X (cone r) f x) (hη : 0 < η)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X (cone r) f x + damping l ν₀ K κ₀ * tapered X (cone r) f x ≤
      price γ ν₀ X B G L A η r P f * Z + source G B * r^(3+ν₀)*P +
        excursion G ν₀ K κ₀ * tapered X (cone (8*K*r)) f x := by
  have hK := hs.band
  have hr := hs.positive
  have hB := blurCost_pos
  have hh := tapered_nn hf.basic (by positivity : 0 < 8*K*r) X x
  exact (test_drift hb hg hγ hf (probe_cone hr) hc hs hκ hF hx hη (by positivity)
    (cone_offer hf.basic hr hK X x) hi).trans_eq (by unfold excursion; ring)

theorem gap_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : γ = -2-2*ν₀) (hf : Regular f ν₀ X B P) (hc : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 < κ₀) (hF : Floor f X κ₀)
    (hh : ‖h‖ ≤ r) (hx : Top X (gap r h) f x) (hη : 0 < η)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * variation b γ X (gap r h) f x + damping l ν₀ K κ₀ * tapered X (gap r h) f x ≤
      price γ ν₀ X B G L A η r P f * Z + source G B * r^(3+ν₀)*P +
        excursion G ν₀ K κ₀ * (8/K) * tapered X (cone (8*K*r)) f x := by
  have hK := hs.band
  have hr := hs.positive
  have hB := blurCost_pos
  have hn := tapered_nn hf.basic (by positivity : 0 < 8*K*r) X x
  exact (test_drift hb hg hγ hf (probe_gap hr hh) hc hs hκ hF hx hη (by positivity)
    (gap_offer hf.basic hr hK hh X x) hi).trans_eq (by unfold excursion; ring)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

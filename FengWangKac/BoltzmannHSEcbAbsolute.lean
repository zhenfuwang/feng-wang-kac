import FengWangKac.BoltzmannHSEcbUpper

/-! # Two-sided compact oscillation bound for the physical collision operator -/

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
theorem negative (hp : Probe r ψ) : Probe r (-ψ) := by
  refine ⟨hp.radius,fun v => ?_,fun v w => ?_,fun v hv => ?_⟩
  · simpa using hp.bound v
  · rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
    exact hp.lip _ _
  simp [hp.zero _ hv]

theorem variation_neg (b : Angular) (γ X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) :
    variation b γ X (-ψ) f x = -variation b γ X ψ f x := by
  simp only [variation,Pi.neg_apply,neg_mul,integral_neg,mul_neg]

theorem masked_neg (b : Angular) (L A r γ : ℝ) (ψ f : Velocity → ℝ)
    (x : Velocity) (p : Pair) :
    masked b L A r γ (-ψ) f x x p = -masked b L A r γ ψ f x x p := by
  simp only [masked,portion,swing,move,gain,Pi.neg_apply,show ∀ a c : ℝ, -a - -c = -(a-c) by intros; ring]
  simp only [mul_neg,integral_neg]

theorem segment_abs (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀) (hv : ν₀ < δ)
    (hp : Probe r ψ) (hx : ‖x‖ ≤ X)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * |variation b γ X ψ f x - gate X x * (∫ p, masked b L A r γ ψ f x x p)| ≤
      segment ν₀ G D A L r M δ := by
  have hr := hp.radius
  have h₁ := upper hf hs hb hg hγ hv hp hx
  have h₂ := upper hf hs hb hg hγ hv (negative hp) hx
  rw [remainder_eq hg hγ hf.toSlice hp hs hi,zero_mul,sub_zero] at h₁
  rw [remainder_eq hg hγ hf.toSlice (negative hp) hs hi,zero_mul,sub_zero,variation_neg] at h₂
  simp only [masked_neg,integral_neg] at h₂
  rw [← abs_of_nonneg (by positivity : 0 ≤ r^ν₀),← abs_mul,abs_le]
  exact ⟨by linarith only [h₂],h₁⟩

def total (ν₀ G D B M δ κ A L r : ℝ) :=
  segment ν₀ G D A L r M δ +
    (compactAllowance ν₀ G D L A M δ δ κ r + remoteAllowance ν₀ G r B M)

theorem variation_abs (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀) (hv : ν₀ < δ)
    (hk : 0 < κ₀) (hF : Floor f X κ₀) (hx : ‖x‖ ≤ X) (hh : ‖h‖ ≤ r)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    r^ν₀ * |variation b γ X (gap r h) f x| ≤ total ν₀ G D B M δ κ₀ A L r := by
  have hr := hs.positive
  have hv' : δ < 1-ν₀ := by linarith [hf.order.2,hf.below]
  have he := (residual_expected hf hs hb hg hγ hk hF hx hh hf.order.1 hv').le
  rw [integral_const_mul] at he
  let Y := gate X x * (∫ p, masked b L A r γ (gap r h) f x x p)
  have hm : r^ν₀ * |Y| ≤ compactAllowance ν₀ G D L A M δ δ κ₀ r +
      remoteAllowance ν₀ G r B M := by
    unfold Y
    rw [abs_mul,abs_of_nonneg (gate_nn _ _),shifted_identity hg hγ hf.toSlice hr]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ r^ν₀)) he
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans abs_integral_le_integral_abs
  have hn := segment_abs hf hs hb hg hγ hv (probe_gap hr hh) hx hi
  let V := variation b γ X (gap r h) f x
  have ht : |V| ≤ |V-Y|+|Y| := by simpa using abs_sub_le V Y 0
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r^ν₀)).trans
    ((mul_add _ _ _).trans_le (add_le_add hn hm))

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannHSEauCompare

/-! # Averaging the remainder on a backward interval -/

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


namespace Setup
variable (H₀ : Setup u ν₀ X t)

def ceiling := H₀.Q t+1

theorem ceiling_pos : 0 < H₀.ceiling := add_pos (H₀.Q_pos t) zero_lt_one

def fee (L A η r k ε : ℝ) :=
  2*k*(influence ν₀ H₀.B H₀.G L A η r * H₀.ceiling +
         localizedCost H₀.γ ν₀ H₀.G L η * ε)

def levy (k : ℝ) := 2*k*source H₀.G H₀.B*H₀.ceiling

structure Budget (L r k ε : ℝ) : Prop where
  scale : 0 < k
  starts : 0 ≤ t-2*k*r^ν₀
  first : (∫ a in Ioc (t-2*k*r^ν₀) t, H₀.Q a) ≤ H₀.ceiling * (2*k*r^ν₀)
  second : (∫ a in Ioc (t-2*k*r^ν₀) t, envelope X (2+ν₀) (L*r) (u a)) ≤ ε * (2*k*r^ν₀)

theorem bill (hs : Separation K A L r) (hη : 0 < η)
    (hw : H₀.Budget L r k ε) (hz : 0 ≤ Z)
    (ha : t-2*k*r^ν₀ ≤ s) (hb : τ ≤ t) :
    (∫ a in Ioc s τ, H₀.total L A η r Z a) / r^ν₀ ≤
    H₀.fee L A η r k ε * Z + H₀.levy k * r^(3+ν₀) := by
  have hr := hs.positive
  have hI : Ioc (t-2*k*r^ν₀) t ⊆ Ioc 0 t := Ioc_subset_Ioc hw.starts le_rfl
  have hi := (H₀.total_int hs.long hr A η Z).mono_set hI
  have hh : ∀ᵐ a ∂volume.restrict (Ioc (t-2*k*r^ν₀) t), 0 ≤ H₀.total L A η r Z a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a haa
    exact H₀.total_nn hs hη hz (hI haa).1.le
  rw [div_le_iff₀ (by positivity : 0 < r^ν₀)]
  refine (setIntegral_mono_set hi hh (ae_of_all _ fun _ h => Ioc_subset_Ioc ha hb h)).trans ?_
  have h₁ := influence_nn hs hη H₀.size H₀.angular.size ν₀
  have h₂ := localizedCost_nn hs.long hη H₀.angular.size H₀.γ ν₀
  have h₃ : 0 ≤ source H₀.G H₀.B*r^(3+ν₀) :=
    mul_nonneg (source_nn H₀.angular.size H₀.size) (by positivity)
  have hq := H₀.integrable.mono_set hI
  have he := (H₀.env_int hs.long hr).mono_set hI
  unfold total price
  rw [integral_add _ (hq.const_mul _),
    integral_mul_const,integral_add (hq.const_mul _) (he.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hw.first h₁)
      (mul_le_mul_of_nonneg_left hw.second h₂)) hz)
      (mul_le_mul_of_nonneg_left hw.first h₃)).trans ?_
  unfold fee levy
  exact le_of_eq (by ring)
  exact ((hq.const_mul _).add (he.const_mul _)).mul_const _

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

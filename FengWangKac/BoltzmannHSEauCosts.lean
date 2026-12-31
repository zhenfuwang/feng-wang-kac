import FengWangKac.BoltzmannHSEatKind

/-! # Integrable remainder for contact at a fixed spatial scale -/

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

theorem Q_pos (a : ℝ) : 0 < H₀.Q a := zero_lt_one.trans_le (H₀.positive _)

def total (L A η r Z a : ℝ) :=
  price H₀.γ ν₀ X H₀.B H₀.G L A η r (H₀.Q a) (u a) * Z +
    source H₀.G H₀.B * r^(3+ν₀) * H₀.Q a

include H₀ in
theorem env_int (hL : 1 ≤ L) (hr : 0 < r) :
    IntegrableOn (fun a => envelope X (2+ν₀) (L*r) (u a)) (Ioc 0 t) :=
  ((time_continuous H₀.path (zero_le_one.trans H₀.high)
    (by positivity : 0 < L*r) (2+ν₀)).mono (Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

theorem total_int (hL : 1 ≤ L) (hr : 0 < r) (A η Z : ℝ) :
    IntegrableOn (H₀.total L A η r Z) (Ioc 0 t) :=
  (((H₀.integrable.const_mul _).add ((H₀.env_int hL hr).const_mul _)).mul_const _).add
    (H₀.integrable.const_mul _)

theorem total_nn (hs : Separation K A L r) (hη : 0 < η)
    (hz : 0 ≤ Z) (ha : 0 ≤ a) :
    0 ≤ H₀.total L A η r Z a := by
  have hr := hs.positive
  have hp := H₀.Q_pos a
  have hd := H₀.path.density a ha
  have he := envelope_nn (zero_le_one.trans H₀.high) hd.integrable hd.nonneg
    (2+ν₀) (mul_pos (zero_lt_one.trans_le hs.long) hr)
  have h₀ := influence_nn hs hη H₀.size H₀.angular.size ν₀
  have h₁ := localizedCost_nn hs.long hη H₀.angular.size H₀.γ ν₀
  have h₂ := source_nn H₀.angular.size H₀.size
  unfold total price
  positivity

def drag (K : ℝ) := damping H₀.l ν₀ K H₀.κ

def echo (K : ℝ) := excursion H₀.G ν₀ K H₀.κ

def quotient := H₀.G * 2 * blurCost / strength H₀.l ν₀

theorem drag_pos (hK : 1 ≤ K) : 0 < H₀.drag K :=
  damping_pos H₀.angles.lower_pos hK H₀.reserve ν₀

theorem echo_pos (hK : 1 ≤ K) : 0 < H₀.echo K :=
  excursion_pos H₀.angular.size hK H₀.reserve ν₀

theorem quotient_pos : 0 < H₀.quotient := by
  have hp := strength_pos H₀.angles.lower_pos ν₀
  have hG := H₀.angular.size
  unfold quotient blurCost
  positivity

theorem echo_eq (hK : 1 ≤ K) (J Z : ℝ) :
    H₀.echo K * J * Z / H₀.drag K = (H₀.quotient / K^3 * J) * Z := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hκ := H₀.reserve
  have hs := strength_pos H₀.angles.lower_pos ν₀
  unfold echo drag excursion damping quotient
  field_simp

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannHSEcqPressure
import FengWangKac.BoltzmannHSEcpTransfer
import FengWangKac.BoltzmannCapMassData

/-! # A backward cylinder from a truncated critical potential on one scale -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
theorem backward (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hB : 0 ≤ B) (hP : 2*(1 + 8 * 48^n * B) ≤ P) (ha : 0 < a)
    (hs : 0 ≤ s) (hst : s ≤ T)
    (hδ : fee γ ν₀ G H P * (T-s) ≤ a^ν₀/2)
    (hc : Budget (u T) a κ B) :
    ∀ t ∈ Icc s T, Budget (u t) a κ P := by
  have hk' : 0 < κ := by linarith
  have hb' : Icc s T ⊆ Ici (0:ℝ) := fun t ht => hs.trans ht.1
  have hd := fee_nonneg (P := P) S.soft (zero_le_one.trans hg.size) (zero_le_one.trans h₀.size)
  have hm : (1:ℝ) ≤ 48^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 48)
  have hP' : 0 < P := by nlinarith [mul_nonneg (show (0:ℝ) ≤ 48^n by positivity) hB]
  have hh : B ≤ P := by nlinarith [mul_le_mul_of_nonneg_right hm hB]
  have hK : 0 < (⟨a^(-κ)*S.modulus,mul_nonneg (by positivity) S.modulus_pos.le⟩ : NNReal) :=
    mul_pos (by positivity) S.modulus_pos
  apply backward_family (Y := fun x t => pressure (u t) a κ x) (A := fun x => P)
    hP' (fun _ => le_rfl) hK (fun x => (pressure_lip hl hk' ha x).mono hb')
    (fun x => (hc x).trans hh)
  intro z hz H' x
  have hδ' := (mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 T)
    (hd hP'.le ν₀)).trans hδ
  have htr (r : ℝ) (hr : a ≤ r) :=
    transfer hl hb hg hν hk' he h₀ (show 1 ≤ n by omega) hP'.le ha
      (hs.trans hz.1) hz.2 hr hδ' H' x
  have hi := compare (hl.density z (hs.trans hz.1)) (hl.density T (hs.trans hst)) ha hk hu hn x htr
  linarith only [hi,hP,hP',mul_le_mul_of_nonneg_left (hc x)
    (show 0 ≤ 8*48^n by positivity)]

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

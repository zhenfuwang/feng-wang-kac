import FengWangKac.BoltzmannHSUdContact

/-! # Exclusion of large positive and negative third differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
theorem exclude (hb : Budget b ν₀ l γ M T c C a A L B)
    (ha : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (hd : Data f M K R)
    (m : Mesh x y z h) (hh : Small h) (ht : t ∈ Ioc 0 T)
    (hu : B*h^2*h^(regularity ν₀ a A) < t*cube x y z f v)
    (hm : ∀ w, cube x y z f w ≤ cube x y z f v)
    (hv : 0 ≤ cube x y z f v + t*cube x y z (Decay.collision (full b γ) f f) v) :
    False := by
  have h₀ := collision_bound hd hf.bounds m hm hγ ha hh.2.1 hh.2.2
  have h₁ := damping_lower hb ha hf m hh ht hd.ctrl.pos hu
  have h₂ := mul_le_mul_of_nonneg_right ht.2
    (show 0 ≤ angularPrice b ν₀ γ M*h^(2-ν₀/2) from
      mul_nonneg (angularPrice_nonneg ha.folded _ _ _) (Real.rpow_pos_of_pos hh.1.1 _).le)
  have h₃ : h^2 ≤ h^(2-ν₀/2) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge m.scale.1 m.scale.2 (by linarith [ha.exponent.1])
  have h₄ := ((le_abs_self _).trans (cube_uniform hd.second m v)).trans
    (mul_le_mul_of_nonneg_left h₃ (mul_nonneg zero_le_two hd.ctrl.pos.le))
  have h₅ := mul_lt_mul_of_pos_right hb.strict (Real.rpow_pos_of_pos hh.1.1 (2-ν₀/2))
  linarith only [h₅,h₄,h₂,h₁,hv,mul_le_mul_of_nonneg_left h₀ ht.1.le]

theorem positive_bound (hb : Budget b ν₀ l γ M T c C a A L B)
    (ha : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hu : LogSolution b γ u T c C a A L) (hs : Strip b γ u T M K R)
    (hh : Small h) (m : Mesh x y z h) (ht : t ∈ Icc 0 T) (v : Velocity) :
    t*cube x y z (u t) v ≤ B*h^2*h^(regularity ν₀ a A) := by
  by_contra! hv
  have hB := hb.positive
  have hh₀ := hh.1.1
  obtain ⟨r,hr,w,hw,hm,hd⟩ := high_contact hs m (by positivity) ht hv
  exact exclude hb ha hγ (hu.slice r (Ioc_subset_Icc_self hr))
    (hs.data r (Ioc_subset_Icc_self hr)) m hh hr hw hm hd

def Modulus (f : Velocity → ℝ) (α B : ℝ) : Prop :=
  ∀ ⦃h x y z⦄, Small h → Mesh x y z h → ∀ v, |cube x y z f v| ≤ B*h^2*h^α

theorem third_modulus (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (ha : PowerAngles b β ν₀ (π/2) l D) (ht : t ∈ Ioc 0 T) :
    ∃ α > 0, ∃ B > 0, Modulus (u t) α B := by
  obtain ⟨M,hM,hs⟩ := strip hu hγ ha.folded
  have hg := (hu.slice _ (Ioc_subset_Icc_self ht)).bounds
  obtain ⟨B,hB⟩ := budget ha hg.lower_pos γ M T C a A L
  refine ⟨regularity ν₀ a A,regularity_pos ha.exponent.1 hg.decay hg.exponent,
    B/t,div_pos hB.positive ht.1,?_⟩
  intro h x y z hh m v
  have hi := positive_bound hB ha hγ hu hs hh m (Ioc_subset_Icc_self ht) v
  have hj := positive_bound hB ha hγ hu hs hh m.flip (Ioc_subset_Icc_self ht) (v+x)
  rw [cube_neg] at hj
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ht.1,
    show |cube x y z (u t) v| * t = |t*cube x y z (u t) v| by
      rw [abs_mul,abs_of_pos ht.1,mul_comm t],abs_le]
  constructor <;> linarith

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann

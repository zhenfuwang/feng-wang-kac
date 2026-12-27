import FengWangKac.BoltzmannDynamicProduction

/-! # A lower bound for accumulated production at a maximum of the conditioned entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

/-- The scale includes the inverse particle number. This makes the estimate at
a maximum slightly stronger than the corresponding test against entropy alone. -/
structure Balance (n : ℕ) (T B : ℝ) (H J : ℝ → ℝ) : Prop where
  continuous : ContinuousOn H (Icc 0 T)
  nonneg : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ H t
  initial : H 0 ≤ 3/(n:ℝ)
  integrable : ∀ t ∈ Icc (0:ℝ) T, IntervalIntegrable J volume 0 t
  upper : ∀ t ∈ Icc (0:ℝ) T,
    H t ≤ H 0 + B*(∫ r in (0:ℝ)..t, H r) + ∫ r in (0:ℝ)..t, J r

def Violation (n : ℕ) (t C : ℝ) (H J : ℝ → ℝ) : Prop :=
  ∃ s ∈ Ioc 0 t, IsMaxOn H (Icc 0 t) s ∧ IntervalIntegrable J volume 0 s ∧
    C * (∫ r in (0:ℝ)..s, H r) + C/(n:ℝ) < ∫ r in (0:ℝ)..s, J r

theorem Balance.maximum (h : Balance n T B H J) (ht : t ∈ Ioc 0 T)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hs : (B+C)*t ≤ 1/2)
    (hl : 2*((3+C)/(n:ℝ)) < H t) :
    Violation n t C H J := by
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  obtain ⟨s,hst,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1.le)
    (h.continuous.mono hsub)
  have hx : H t ≤ H s := hm (right_mem_Icc.mpr ht.1.le)
  have hw := hsub hst
  have hi : IntervalIntegrable H volume 0 s :=
    (h.continuous.mono (Icc_subset_Icc le_rfl hw.2)).intervalIntegrable_of_Icc hw.1
  have he := intervalIntegral.integral_mono_on hw.1 hi intervalIntegrable_const
    (fun r hr => show H r ≤ H s from hm (Icc_subset_Icc le_rfl hst.2 hr))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  have hc := add_nonneg hB hC
  have hy := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hst.2 hc).trans hs) (h.nonneg s hw)
  rw [add_div] at hl
  have hp : C * (∫ r in (0:ℝ)..s, H r) + C/(n:ℝ) < ∫ r in (0:ℝ)..s, J r := by
    linarith only [h.upper s hw,h.initial,hl,hx,mul_le_mul_of_nonneg_left he hc,hy]
  refine ⟨s,⟨?_,hst.2⟩,hm,h.integrable s hw,hp⟩
  refine lt_of_le_of_ne hst.1 ?_
  rintro rfl
  simp only [intervalIntegral.integral_same,mul_zero,zero_add] at hp
  exact (not_lt_of_ge (by positivity)) hp

end Packets.Dynamic

end FengWangKac.Boltzmann

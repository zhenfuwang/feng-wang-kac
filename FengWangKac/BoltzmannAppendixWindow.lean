import FengWangKac.BoltzmannAppendixTimeLimit

/-! # Equicontinuity of stopped solutions with a common logarithmic estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open Decay

structure Window (W : Rate) (u : ℝ → Velocity → ℝ) (T c C a A L : ℝ) : Prop where
  time : 0 ≤ T
  slice : ∀ t ∈ Icc 0 T, LogSlice (u t) c C a A L
  integrable : ∀ v, IntervalIntegrable (fun t => collision W (u t) (u t) v) volume 0 T
  equation : ∀ v, ∀ t ∈ Icc 0 T,
    u t v = u 0 v + ∫ r in (0:ℝ)..t, collision W (u r) (u r) v

def timePrice (b : Angular) (γ C a L : ℝ) :=
  secondPrice C a L 8 * secondPrice C a L 8 * price 4 b γ

theorem timePrice_nonneg (b : Angular) (γ C a L : ℝ) : 0 ≤ timePrice b γ C a L :=
  mul_nonneg (mul_self_nonneg _) (price_nonneg _ _ _)

theorem collision_cap (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W z ≤ full b γ z) (v : Velocity) :
    ‖collision W f f v‖ ≤ timePrice b γ C a L := by
  have h := slice_second hf (2*4)
  rw [Real.norm_eq_abs]
  exact (h.collision_bound h hb hγ hw le_rfl v).trans
    (mul_le_of_le_one_right (timePrice_nonneg _ _ _ _ _) (tail_one _ _))

theorem Window.time_bound (h : Window W u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W z ≤ full b γ z) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (v : Velocity) :
    |u t v - u s v| ≤ timePrice b γ C a L * |t-s| := by
  have hi := h.integrable v
  have hs' := hi.mono_set (c := 0) (d := s)
    (by rw [uIcc_of_le h.time]; exact uIcc_subset_Icc (left_mem_Icc.mpr h.time) hs)
  have ht' := hi.mono_set (c := s) (d := t)
    (by rw [uIcc_of_le h.time]; exact uIcc_subset_Icc hs ht)
  rw [h.equation v t ht,h.equation v s hs,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hs' ht',add_sub_cancel_left,
    ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    collision_cap (h.slice r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))) hb hγ hw v

theorem Window.frozen_slice (h : Window W u T c C a A L) (t : ℝ) :
    LogSlice (freeze u T t) c C a A L :=
  h.slice _ ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩

theorem Window.frozen_time (h : Window W u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W z ≤ full b γ z) (s t : ℝ) (v : Velocity) :
    |freeze u T t v - freeze u T s v| ≤ timePrice b γ C a L * |t-s| := by
  have ht (r : ℝ) : min T (max r 0) ∈ Icc 0 T :=
    ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩
  refine (h.time_bound hb hγ hw (ht s) (ht t) v).trans
    (mul_le_mul_of_nonneg_left ?_ (timePrice_nonneg _ _ _ _ _))
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (abs_max_sub_max_le_abs t s 0))
  simp

theorem slice_lipschitz (hf : LogSlice f c C a A L) (v w : Velocity) :
    |f v - f w| ≤ firstPrice C a L 0 * ‖v-w‖ := by
  have h := slice_first hf 0
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth z) (fun z _ => (h.derivative.value z).trans
      (mul_le_of_le_one_right h.nonneg (tail_one _ _))) (mem_univ w) (mem_univ v)

end Appendix

end FengWangKac.Boltzmann

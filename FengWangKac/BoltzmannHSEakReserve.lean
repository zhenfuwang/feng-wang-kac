import FengWangKac.BoltzmannHSEakStep

/-! # A radial reserve and an angular band for coercive testing -/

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

def bump (d : ℝ) := max 0 (1-|2*d-3|)

theorem bump_mem (d : ℝ) : bump d ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

theorem bump_pos (h : bump d ≠ 0) : d ∈ Ioo (1:ℝ) 2 := by
  have he : 0 < 1-|2*d-3| := lt_of_not_ge fun hh => h (max_eq_left hh)
  have ht := abs_lt.mp (by linarith : |2*d-3| < 1)
  constructor <;> linarith

theorem bump_lip (d s : ℝ) : |bump d-bump s| ≤ 2*|d-s| := by
  have ht := abs_abs_sub_abs_le_abs_sub (2*d-3) (2*s-3)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  have hx := abs_nonneg (d-s)
  rw [abs_le] at ht
  unfold bump
  rw [abs_le]
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith

theorem bump_cont : Continuous bump := by unfold bump; fun_prop

def ribbon (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :=
  if bend e σ ∈ Ioc s (2*s) then b (dot e σ) else 0

theorem ribbon_mem (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    ribbon b e s σ ∈ Icc 0 (wide b e s σ) := by
  by_cases h : bend e σ ∈ Ioc s (2*s)
  · rw [ribbon,if_pos h,wide,if_pos h.1]
    exact ⟨b.nonneg _,le_rfl⟩
  rw [ribbon,if_neg h]
  exact ⟨le_rfl,wide_nn _ _ _ _⟩

theorem ribbon_nn (b : Angular) (e : Direction) (s : ℝ) (σ : Direction) :
    0 ≤ ribbon b e s σ := (ribbon_mem b e s σ).1

theorem ribbon_meas (b : Angular) (e : Direction) (s : ℝ) :
    Measurable (ribbon b e s) :=
  Measurable.ite ((bend_meas e) measurableSet_Ioc)
    (b.measurable.comp (measurable_dot e)) measurable_const

theorem ribbon_bound (hb : Charges b ν₀ G) (e : Direction) (hs : 0 < s) :
    Expected surface (ribbon b e s) (G*s^(-ν₀)) :=
  (hb.long e hs).mono (ribbon_meas b e s) (ribbon_nn b e s)
    (fun σ => (ribbon_mem b e s σ).2)

theorem ribbon_brief (h : 2*s ≤ R) (b : Angular) (e σ : Direction) :
    ribbon b e s σ ≤ brief b e R σ := by
  by_cases ht : bend e σ ∈ Ioc s (2*s)
  · rw [ribbon,if_pos ht,brief,if_pos (ht.2.trans h)]
  rw [ribbon,if_neg ht]
  exact brief_nn _ _ _ _

def reserve (b : Angular) (s X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) :=
  bump ‖x-w‖ * (∫ σ, ribbon b (incoming (x,w)) s σ * step X ψ f x w σ ∂surface)

theorem step_ribbon (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (X : ℝ) (x w : Velocity) (hs : 0 < s) :
    Integrable (fun σ => ribbon b (incoming (x,w)) s σ * step X ψ f x w σ) surface := by
  have hm : Measurable (step X ψ f x w) := by
    have hh := (step_meas hp hf X x).comp
      (show Measurable (fun σ : Direction => (w,σ)) from measurable_const.prodMk measurable_id)
    simp only [Function.comp_def,Function.uncurry] at hh
    exact hh
  simp_rw [mul_comm (ribbon b (incoming (x,w)) s _)]
  exact ((ribbon_bound hb (incoming (x,w)) hs).integrable.bdd_mul hm.aestronglyMeasurable
    ⟨2,fun σ => (Real.norm_eq_abs _).trans_le (step_abs hp hf X x w σ)⟩)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

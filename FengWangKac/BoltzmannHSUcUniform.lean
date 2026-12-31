import FengWangKac.BoltzmannHSUcClassical
import FengWangKac.BoltzmannAppendixDiagonal

/-! # Uniform mixed quotients on stopped cutoff trajectories -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay
variable {b' : Angular} {S : Set (Velocity → ℝ)} {d : ℝ}

theorem mix_cauchy (hf : CauchyAt f ε δ) (hg : CauchyAt g ε δ) (hd : d ∈ Icc 0 1) :
    CauchyAt (mix d f g) ε δ := by
  intro ξ η hξ hη p hp q hq p' hp' q' hq' v
  change |gap ξ η p q p' q' (mix d f g) v| ≤ ε
  unfold mix
  rw [gap_add,gap_scale,gap_scale]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hd.2),abs_of_nonneg hd.1]
  have h₁ : |gap ξ η p q p' q' f v| ≤ ε := hf ξ η hξ hη p hp q hq p' hp' q' hq' v
  have h₂ : |gap ξ η p q p' q' g v| ≤ ε := hg ξ η hξ hη p hp q hq p' hp' q' hq' v
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd.2))
    (mul_le_mul_of_nonneg_left h₂ hd.1)).trans_eq (by ring)

def mixtures (f : Velocity → ℝ) (s : ℝ) :=
  {g : Velocity → ℝ | ∃ d ∈ Icc (0:ℝ) 1, g = approximation f s d}

theorem approximations (hf : Datum f C a L) (hs : s ∈ Ioc 0 1) :
    UniformMixed (mixtures f s) := by
  intro ε hε
  obtain ⟨δ,hδ,hi⟩ := initial hf ε hε
  obtain ⟨r,hr,hg⟩ := initial (tail_datum hs) ε hε
  refine ⟨min (min δ r) 1,⟨lt_min (lt_min hδ hr) zero_lt_one,min_le_right _ _⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact mix_cauchy (hi.reduce le_rfl ((min_le_left _ _).trans (min_le_left _ _)))
    (hg.reduce le_rfl ((min_le_left _ _).trans (min_le_right _ _))) hd

theorem window_solution (h : Window (full b γ) u T c C a A L) :
    LogSolution b γ u T c C a A L := by
  have he (t) (ht : t ∈ Icc (0:ℝ) T) :
      collision (full b γ) (u t) (u t) = softQ b γ (u t) := by
    exact collision_self b γ (h.slice t ht).density
  refine ⟨h.time,h.slice,fun v => ?_,fun v t ht => ?_⟩
  · refine (h.integrable v).congr ?_
    rw [uIoc_of_le h.time]
    intro t ht
    exact congrFun (he t (Ioc_subset_Icc_self ht)) v
  rw [h.equation v t ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro z hz
  exact congrFun (he z ⟨hz.1,hz.2.trans ht.2⟩) v

def windows (S : Set (Velocity → ℝ)) (b : Angular) (γ T c C a A L : ℝ) :=
  {f : Velocity → ℝ | ∃ (b' : Angular) (u : ℝ → Velocity → ℝ) (τ t : ℝ), Below b' b ∧
    Window (full b' γ) u τ c C a A L ∧ u 0 ∈ S ∧ τ ≤ T ∧ f = freeze u τ t}

theorem frozen_time (u : ℝ → Velocity → ℝ) (h : 0 ≤ τ) (t : ℝ) :
    ∃ r ∈ Icc (0:ℝ) τ, u r = freeze u τ t :=
  ⟨min τ (max t 0),⟨le_min h (le_max_right _ _),min_le_left _ _⟩,rfl⟩

theorem UniformMixed.windows (hS : UniformMixed S) (hb : FirstMoment b) (hγ : VerySoft γ)
    (T c C a A L : ℝ) :
    UniformMixed (ClassicalUpgrade.windows S b γ T c C a A L) := by
  obtain ⟨M,hM,hi⟩ := data C a L
  by_cases hx : ∃ f, LogSlice f c C a A L
  · obtain ⟨f,hf⟩ := hx
    have hh := hi hf
    apply (hS.iterate hb hγ hM.le hh.nonneg hh.decay T).subset
    rintro _ ⟨b',u,τ,t,hs,hu,hi',ht,rfl⟩
    obtain ⟨r,hr,he⟩ := frozen_time u hu.time t
    have hw := window_solution hu
    refine ⟨b',u,τ,r,hs,⟨hu.time,Continuation.joint hw,fun z hz => hi (hu.slice z hz),?_⟩,
      hi',hr,hr.2.trans ht,he⟩
    intro z hz v
    rw [collision_self b' γ (hu.slice z hz).density]
    exact Continuation.time_within hw hs.folded hγ hz v
  intro ε _
  refine ⟨1,⟨zero_lt_one,le_rfl⟩,?_⟩
  rintro _ ⟨b',u,τ,t,_,hu,_⟩
  exact (hx ⟨_,hu.slice 0 (left_mem_Icc.mpr hu.time)⟩).elim

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann

import FengWangKac.KacProcessInitial
import FengWangKac.SharpSmoothTransport

/-! # Uniqueness and normalized realization of radially dominated initial laws -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem Packet.radial_input (h : Packet W f) : Sharp.RadialInput f :=
  ⟨h.int,h.pos,W,h.bound⟩

theorem Packet.unique_solution (h : Packet W f) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (hi : F 0 =ᵐ[volume] f) : UniqueWeakKacFrom F := by
  intro G hG hg t ht
  exact (Sharp.WeakTransport.of_solution hF h.radial_input hi t).unique
    (Sharp.WeakTransport.of_solution hG h.radial_input (hg.symm.trans hi) t)
    hn ht EventuallyEq.rfl

theorem Packet.normalized_solution (h : Packet W f) (hn : 0 < N) (hm : (∫ V, f V) = 1) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧ F 0 = f ∧
      UniqueWeakKacFrom F ∧ EnergyLocallyBounded F := by
  obtain ⟨F,hF,hb,he⟩ := h.radial_input.realize zero_lt_one hm
  have h₀ : F 0 = f := by simpa only [one_mul] using he.symm
  exact ⟨F,hF,h₀,h.unique_solution hn hF (EventuallyEq.of_eq h₀),hb⟩

end FengWangKac.KacProcess

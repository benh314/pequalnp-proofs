import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7094

def PL : List Nat := [2, 5, 8, 11, 14, 20, 26, 31, 35, 36, 42, 55, 61, 62]
def ZL : List Nat := [0, 7, 10, 10, 10, 22, 10, 30, 3, 38, 10, 51, 63, 46, 7, 0, 13, 15, 15, 21, 30, 29, 39, 4, 47, 53, 53, 63, 10, 13, 0, 10, 12, 28, 10, 30, 43, 12, 10, 63, 57, 46, 10, 15, 10, 0, 15, 30, 10, 15, 43, 47, 43, 63, 63, 63, 10, 15, 12, 15, 0, 30, 30, 30, 47, 46, 46, 63, 63, 46, 22, 21, 28, 30, 30, 0, 30, 30, 53, 52, 52, 53, 53, 52, 10, 30, 10, 10, 30, 30, 0, 30, 59, 52, 10, 63, 63, 30, 30, 29, 30, 15, 30, 30, 30, 0, 63, 63, 63, 63, 63, 63, 3, 39, 43, 43, 47, 53, 59, 63, 0, 39, 43, 51, 63, 63, 38, 4, 12, 47, 46, 52, 52, 63, 39, 0, 46, 53, 53, 52, 10, 47, 10, 43, 46, 52, 10, 63, 43, 46, 0, 63, 63, 46, 51, 53, 63, 63, 63, 53, 63, 63, 51, 53, 63, 0, 63, 63, 63, 53, 57, 63, 63, 53, 63, 63, 63, 53, 63, 63, 0, 63, 46, 63, 46, 63, 46, 52, 30, 63, 63, 52, 46, 63, 63, 0]
def pt (a : Fin 14) (i : Fin 6) : Bool := (PL.getD a.val 0).testBit i.val
def zp (a b : Fin 14) (i : Fin 6) : Bool := (ZL.getD (a.val * 14 + b.val) 0).testBit i.val

theorem ones : ∀ a : Fin 14, Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (∑ i : Fin 6, if pt a i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pairs : ∀ a b : Fin 14, a ≠ b → Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (∑ i : Fin 6, if zp a b i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i : Fin 6, zp a b i = pt a i ∨ zp a b i = pt b i := by
  decide +kernel

end PEqualNP.Outside.L_lib_7094

theorem PEqualNP.Outside.L_lib_7094 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2375371110 : Nat) + (1975792959 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hex : ∀ a : Fin 14, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if PEqualNP.Outside.L_lib_7094.pt a i then 1 else 0) :=
    fun a => (hcov (PEqualNP.Outside.L_lib_7094.pt a)).mp (PEqualNP.Outside.L_lib_7094.ones a)
  choose f hf hfit using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨hz0, hz⟩ := PEqualNP.Outside.L_lib_7094.pairs a b hne
    have h1 : ∀ i : Fin 6, f a i = (2 : Fin 3) ∨ f a i = (if PEqualNP.Outside.L_lib_7094.zp a b i then 1 else 0) := by
      intro i
      rcases hz i with h | h
      · rw [h]
        exact hfit a i
      · rw [h, hab]
        exact hfit b i
    have h2 := (hcov (PEqualNP.Outside.L_lib_7094.zp a b)).mpr ⟨f a, hf a, h1⟩
    have h3 : true = false := h2.symm.trans hz0
    exact Bool.noConfusion h3
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := cover) f (fun a _ => hf a) (fun a _ b _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

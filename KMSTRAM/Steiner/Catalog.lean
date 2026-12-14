import KMSTRAM.Steiner.Colours

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerCatalog : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

def rawRequests (G : Graph) (X : List Nat) (H : Nat) :=
  (pairs X).flatMap (fun e => (Test.words (wires G) (depth H)).map (Request.mk e))

theorem pair_valid {Z : List Nat} {F : Graph} {b : Wire}
    (valid : Z ⊆ List.range F.n) (h : b ∈ pairs Z) : b ∈ wires F :=
  mem_pairs.mpr ⟨valid (mem_pairs.mp h).1,valid (mem_pairs.mp h).2⟩

theorem raw_valid {Z : List Nat} {F : Graph} {a : Request}
    (valid : Z ⊆ List.range F.n) (h : a ∈ rawRequests F Z H) :
    a.path ⊆ wires F ∧ a.link ∈ wires F := by
  obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  exact ⟨(Test.words_iff.mp hp).1,pair_valid valid he⟩

theorem GraphRun.requestRun (g : GraphRun src x G)
    (l : Fast src x (fun j => row Data.atom (X j))) (valid : ∀ j, X j ⊆ List.range (G j).n)
    (H : Nat) : Fast src x (fun j => net (requests (G j) (X j) H)) := by
  have links := l.allPairs g.space
  let ps j := pairs (X j)
  let ix (m : Slots ps) := m.1
  have words := g.wiresRun.enumerate (g.wiresRun.len g.space)
    (Counter.const _ _ (depth H)) (M := depth H) (fun _ => Nat.le_refl _)
  let seqs (m : Slots ps) := Test.words (wires (G m.1)) (depth H)
  have arg := Fast.id (fun m : Slots ps => src m.1)
    (fun m => .pair (x m.1) (wire (item ps m)))
  have sub := Fast.id (fun m : Slots seqs => src m.1.1)
    (fun m => .pair (.pair (x m.1.1) (wire (item ps m.1))) (row wire (item seqs m)))
  have candidates : Fast src x (fun j => net (rawRequests (G j) (X j) H)) :=
    links.dflatMap g.space (fun _ => request)
      (fun j e => (Test.words (wires (G j)) (depth H)).map (Request.mk e))
      ((arg.fst.comp (words.pull ix)).map ((words.len g.space).pull ix) request
        (fun m => Request.mk (item ps m)) (sub.fst.snd.pair sub.snd))
  let rs j := rawRequests (G j) (X j) H
  have env := Fast.id (fun m : Slots rs => src m.1)
    (fun m => .pair (x m.1) (request (item rs m)))
  have ok (m : Slots rs) := raw_valid (valid m.1) (item_mem rs m)
  have test := (g.slots candidates).tiedRun env.snd.snd (fun m => (ok m).1)
    env.snd.fst (fun m => (ok m).2)
  exact candidates.dfilter g.space (fun _ r => decide (Tied r.path r.link))
    (test.congr (by simp [rs]))

theorem GraphRun.blockRun (g : GraphRun src x G)
    (l : Fast src x (fun j => row Data.atom (X j))) (valid : ∀ j, X j ⊆ List.range (G j).n)
    (H : Nat) : Fast src x (fun j => row net (blocks (G j) (X j) H)) := by
  have letters := g.requestRun l valid H
  exact letters.enumerate (letters.len g.space) (Counter.const _ _ (Steiner.width H))
    (M := Steiner.width H) (fun _ => Nat.le_refl _)

end KMST.RAM

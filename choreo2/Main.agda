{-# OPTIONS --guardedness #-}
module Main where

open import IO 

module _ where 
  -- just make sure everything is compiling correctly :>
  open import Choreo

main : Main 
main = run do 
  putStrLn "hello, world!"